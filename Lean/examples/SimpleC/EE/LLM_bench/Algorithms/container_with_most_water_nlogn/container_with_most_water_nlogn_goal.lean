import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_lib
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

noncomputable def mergeHeightIndexRunsNLogN_safety_wit_1 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : ((Znth i source_h (0 : Int)) >= (Znth j source_h (0 : Int)))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Int) (source_h)) = count)) (PreH5 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH6 : (((@Zlength Int) (dest0_h)) = count)) (PreH7 : (((@Zlength Int) (dest0_i)) = count)) (PreH8 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH9 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left)) + (j - middle)))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full destinationIndex count ((@replace_Znth Int) (output) ((Znth i source_i (0 : Int))) (dest_i)))
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth i source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)
  ** ((( &( "sourceHeight" ) )) # Ptr |-> (sourceHeight))
  ** ((( &( "sourceIndex" ) )) # Ptr |-> (sourceIndex))
  ** ((( &( "destinationHeight" ) )) # Ptr |-> (destinationHeight))
  ** ((( &( "destinationIndex" ) )) # Ptr |-> (destinationIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "middle" ) )) # Int |-> (middle))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "output" ) )) # Int |-> (output))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def mergeHeightIndexRunsNLogN_safety_wit_2 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : ((Znth i source_h (0 : Int)) < (Znth j source_h (0 : Int)))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Int) (source_h)) = count)) (PreH5 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH6 : (((@Zlength Int) (dest0_h)) = count)) (PreH7 : (((@Zlength Int) (dest0_i)) = count)) (PreH8 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH9 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left)) + (j - middle)))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full destinationIndex count ((@replace_Znth Int) (output) ((Znth j source_i (0 : Int))) (dest_i)))
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth j source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)
  ** ((( &( "sourceHeight" ) )) # Ptr |-> (sourceHeight))
  ** ((( &( "sourceIndex" ) )) # Ptr |-> (sourceIndex))
  ** ((( &( "destinationHeight" ) )) # Ptr |-> (destinationHeight))
  ** ((( &( "destinationIndex" ) )) # Ptr |-> (destinationIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "middle" ) )) # Int |-> (middle))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "output" ) )) # Int |-> (output))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def mergeHeightIndexRunsNLogN_safety_wit_3 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : ((Znth i source_h (0 : Int)) >= (Znth j source_h (0 : Int)))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Int) (source_h)) = count)) (PreH5 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH6 : (((@Zlength Int) (dest0_h)) = count)) (PreH7 : (((@Zlength Int) (dest0_i)) = count)) (PreH8 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH9 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left)) + (j - middle)))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full destinationIndex count ((@replace_Znth Int) (output) ((Znth i source_i (0 : Int))) (dest_i)))
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth i source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)
  ** ((( &( "sourceHeight" ) )) # Ptr |-> (sourceHeight))
  ** ((( &( "sourceIndex" ) )) # Ptr |-> (sourceIndex))
  ** ((( &( "destinationHeight" ) )) # Ptr |-> (destinationHeight))
  ** ((( &( "destinationIndex" ) )) # Ptr |-> (destinationIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "middle" ) )) # Int |-> (middle))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "output" ) )) # Int |-> (output))
|--
  “ ((output + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (output + 1)) ”

noncomputable def mergeHeightIndexRunsNLogN_safety_wit_4 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : ((Znth i source_h (0 : Int)) < (Znth j source_h (0 : Int)))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Int) (source_h)) = count)) (PreH5 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH6 : (((@Zlength Int) (dest0_h)) = count)) (PreH7 : (((@Zlength Int) (dest0_i)) = count)) (PreH8 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH9 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left)) + (j - middle)))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full destinationIndex count ((@replace_Znth Int) (output) ((Znth j source_i (0 : Int))) (dest_i)))
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth j source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)
  ** ((( &( "sourceHeight" ) )) # Ptr |-> (sourceHeight))
  ** ((( &( "sourceIndex" ) )) # Ptr |-> (sourceIndex))
  ** ((( &( "destinationHeight" ) )) # Ptr |-> (destinationHeight))
  ** ((( &( "destinationIndex" ) )) # Ptr |-> (destinationIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "middle" ) )) # Int |-> (middle))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
  ** ((( &( "output" ) )) # Int |-> (output))
|--
  “ ((output + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (output + 1)) ”

noncomputable def mergeHeightIndexRunsNLogN_safety_wit_5 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : (i < middle)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  ((( &( "sourceHeight" ) )) # Ptr |-> (sourceHeight))
  ** ((( &( "sourceIndex" ) )) # Ptr |-> (sourceIndex))
  ** ((( &( "destinationHeight" ) )) # Ptr |-> (destinationHeight))
  ** ((( &( "destinationIndex" ) )) # Ptr |-> (destinationIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "middle" ) )) # Int |-> (middle))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "output" ) )) # Int |-> (output))
  ** (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h)
  ** (intArray.full destinationIndex count dest_i)
|--
  “ False ”

noncomputable def mergeHeightIndexRunsNLogN_safety_wit_6 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (j : Int) (i : Int) (output : Int) ,
forall (PreH1 : (i < middle)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : (j = right)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full destinationIndex count ((@replace_Znth Int) (output) ((Znth i source_i (0 : Int))) (dest_i)))
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth i source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)
  ** ((( &( "sourceHeight" ) )) # Ptr |-> (sourceHeight))
  ** ((( &( "sourceIndex" ) )) # Ptr |-> (sourceIndex))
  ** ((( &( "destinationHeight" ) )) # Ptr |-> (destinationHeight))
  ** ((( &( "destinationIndex" ) )) # Ptr |-> (destinationIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "middle" ) )) # Int |-> (middle))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "output" ) )) # Int |-> (output))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def mergeHeightIndexRunsNLogN_safety_wit_7 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (j : Int) (i : Int) (output : Int) ,
forall (PreH1 : (i < middle)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : (j = right)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full destinationIndex count ((@replace_Znth Int) (output) ((Znth i source_i (0 : Int))) (dest_i)))
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth i source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)
  ** ((( &( "sourceHeight" ) )) # Ptr |-> (sourceHeight))
  ** ((( &( "sourceIndex" ) )) # Ptr |-> (sourceIndex))
  ** ((( &( "destinationHeight" ) )) # Ptr |-> (destinationHeight))
  ** ((( &( "destinationIndex" ) )) # Ptr |-> (destinationIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "middle" ) )) # Int |-> (middle))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** ((( &( "output" ) )) # Int |-> (output))
|--
  “ ((output + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (output + 1)) ”

noncomputable def mergeHeightIndexRunsNLogN_safety_wit_8 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : (j < right)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full destinationIndex count ((@replace_Znth Int) (output) ((Znth j source_i (0 : Int))) (dest_i)))
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth j source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)
  ** ((( &( "sourceHeight" ) )) # Ptr |-> (sourceHeight))
  ** ((( &( "sourceIndex" ) )) # Ptr |-> (sourceIndex))
  ** ((( &( "destinationHeight" ) )) # Ptr |-> (destinationHeight))
  ** ((( &( "destinationIndex" ) )) # Ptr |-> (destinationIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "middle" ) )) # Int |-> (middle))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "output" ) )) # Int |-> (output))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def mergeHeightIndexRunsNLogN_safety_wit_9 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : (j < right)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full destinationIndex count ((@replace_Znth Int) (output) ((Znth j source_i (0 : Int))) (dest_i)))
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth j source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)
  ** ((( &( "sourceHeight" ) )) # Ptr |-> (sourceHeight))
  ** ((( &( "sourceIndex" ) )) # Ptr |-> (sourceIndex))
  ** ((( &( "destinationHeight" ) )) # Ptr |-> (destinationHeight))
  ** ((( &( "destinationIndex" ) )) # Ptr |-> (destinationIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "middle" ) )) # Int |-> (middle))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
  ** ((( &( "output" ) )) # Int |-> (output))
|--
  “ ((output + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (output + 1)) ”

noncomputable def mergeHeightIndexRunsNLogN_entail_wit_1 : Prop :=
  (
forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) ,
forall (PreH1 : (((@Zlength Int) (source_h)) = count)) (PreH2 : (((@Zlength Int) (source_i)) = count)) (PreH3 : (((@Zlength Int) (dest0_h)) = count)) (PreH4 : (((@Zlength Int) (dest0_i)) = count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : (left <= middle)) (PreH7 : (middle <= right)) (PreH8 : (right <= count)) (PreH9 : (HeightIndexRangeDescendingNLogN source_h left middle)) (PreH10 : (HeightIndexRangeDescendingNLogN source_h middle right)) ,
  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest0_h)
  ** (intArray.full destinationIndex count dest0_i)
|--
  EX dest_h : (List Int), EX dest_i : (List Int),
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= left) ” &&
  “ (left <= middle) ” &&
  “ (middle <= middle) ” &&
  “ (middle <= right) ” &&
  “ (right <= count) ” &&
  “ (left = ((left + (left - left)) + (middle - middle))) ” &&
  “ (left <= left) ” &&
  “ (left <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right left middle left) ”
  &&  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h)
  ** (intArray.full destinationIndex count dest_i)
) ∨
(
forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (count : Int) (left : Int) (middle : Int) (right : Int) ,
forall (PreH1 : (((@Zlength Int) (source_h)) = count)) (PreH2 : (((@Zlength Int) (source_i)) = count)) (PreH3 : (((@Zlength Int) (dest0_h)) = count)) (PreH4 : (((@Zlength Int) (dest0_i)) = count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : (left <= middle)) (PreH7 : (middle <= right)) (PreH8 : (right <= count)) (PreH9 : (HeightIndexRangeDescendingNLogN source_h left middle)) (PreH10 : (HeightIndexRangeDescendingNLogN source_h middle right)) ,
  TT && emp 
|--
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest0_h dest0_i left middle right left middle left) ”
  &&  emp
)

noncomputable def mergeHeightIndexRunsNLogN_entail_wit_1_split_goal_1 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (count : Int) (left : Int) (middle : Int) (right : Int) ,
forall (PreH1 : (((@Zlength Int) (source_h)) = count)) (PreH2 : (((@Zlength Int) (source_i)) = count)) (PreH3 : (((@Zlength Int) (dest0_h)) = count)) (PreH4 : (((@Zlength Int) (dest0_i)) = count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : (left <= middle)) (PreH7 : (middle <= right)) (PreH8 : (right <= count)) (PreH9 : (HeightIndexRangeDescendingNLogN source_h left middle)) (PreH10 : (HeightIndexRangeDescendingNLogN source_h middle right)) ,
  (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest0_h dest0_i left middle right left middle left)

noncomputable def mergeHeightIndexRunsNLogN_entail_wit_2_1 : Prop :=
  (
forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : ((Znth i source_h (0 : Int)) >= (Znth j source_h (0 : Int)))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Int) (source_h)) = count)) (PreH5 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH6 : (((@Zlength Int) (dest0_h)) = count)) (PreH7 : (((@Zlength Int) (dest0_i)) = count)) (PreH8 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH9 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left)) + (j - middle)))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full destinationIndex count ((@replace_Znth Int) (output) ((Znth i source_i (0 : Int))) (dest_i)))
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth i source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)
|--
  EX dest_h_2 : (List Int), EX dest_i_2 : (List Int),
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h_2)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i_2)) = ((@Zlength Int) (dest0_i))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= (i + 1)) ” &&
  “ ((i + 1) <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ ((output + 1) = ((left + ((i + 1) - left)) + (j - middle))) ” &&
  “ (left <= (output + 1)) ” &&
  “ ((output + 1) <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h_2 dest_i_2 left middle right (i + 1) j (output + 1)) ”
  &&  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h_2)
  ** (intArray.full destinationIndex count dest_i_2)
) ∨
(
forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : ((Znth i source_h (0 : Int)) >= (Znth j source_h (0 : Int)))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Int) (source_h)) = count)) (PreH5 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH6 : (((@Zlength Int) (dest0_h)) = count)) (PreH7 : (((@Zlength Int) (dest0_i)) = count)) (PreH8 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH9 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left)) + (j - middle)))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  TT && emp 
|--
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i ((@replace_Znth Int) (((left + (i - left)) + (j - middle))) ((Znth i source_h (0 : Int))) (dest_h)) ((@replace_Znth Int) (((left + (i - left)) + (j - middle))) ((Znth i source_i (0 : Int))) (dest_i)) left middle right (i + 1) j (((left + (i - left)) + (j - middle)) + 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((left + (i - left)) + (j - middle))) ((Znth i source_i (0 : Int))) (dest_i)))) = count) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((left + (i - left)) + (j - middle))) ((Znth i source_h (0 : Int))) (dest_h)))) = count) ”
  &&  emp
)

noncomputable def mergeHeightIndexRunsNLogN_entail_wit_2_1_split_goal_1 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : ((Znth i source_h (0 : Int)) >= (Znth j source_h (0 : Int)))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Int) (source_h)) = count)) (PreH5 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH6 : (((@Zlength Int) (dest0_h)) = count)) (PreH7 : (((@Zlength Int) (dest0_i)) = count)) (PreH8 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH9 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left)) + (j - middle)))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (MergePrefixStateNLogN source_h source_i dest0_h dest0_i ((@replace_Znth Int) (((left + (i - left)) + (j - middle))) ((Znth i source_h (0 : Int))) (dest_h)) ((@replace_Znth Int) (((left + (i - left)) + (j - middle))) ((Znth i source_i (0 : Int))) (dest_i)) left middle right (i + 1) j (((left + (i - left)) + (j - middle)) + 1))

noncomputable def mergeHeightIndexRunsNLogN_entail_wit_2_1_split_goal_2 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : ((Znth i source_h (0 : Int)) >= (Znth j source_h (0 : Int)))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Int) (source_h)) = count)) (PreH5 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH6 : (((@Zlength Int) (dest0_h)) = count)) (PreH7 : (((@Zlength Int) (dest0_i)) = count)) (PreH8 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH9 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left)) + (j - middle)))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (((@Zlength Int) (((@replace_Znth Int) (((left + (i - left)) + (j - middle))) ((Znth i source_i (0 : Int))) (dest_i)))) = count)

noncomputable def mergeHeightIndexRunsNLogN_entail_wit_2_1_split_goal_3 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : ((Znth i source_h (0 : Int)) >= (Znth j source_h (0 : Int)))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Int) (source_h)) = count)) (PreH5 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH6 : (((@Zlength Int) (dest0_h)) = count)) (PreH7 : (((@Zlength Int) (dest0_i)) = count)) (PreH8 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH9 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left)) + (j - middle)))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (((@Zlength Int) (((@replace_Znth Int) (((left + (i - left)) + (j - middle))) ((Znth i source_h (0 : Int))) (dest_h)))) = count)

noncomputable def mergeHeightIndexRunsNLogN_entail_wit_2_2 : Prop :=
  (
forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : ((Znth i source_h (0 : Int)) < (Znth j source_h (0 : Int)))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Int) (source_h)) = count)) (PreH5 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH6 : (((@Zlength Int) (dest0_h)) = count)) (PreH7 : (((@Zlength Int) (dest0_i)) = count)) (PreH8 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH9 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left)) + (j - middle)))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full destinationIndex count ((@replace_Znth Int) (output) ((Znth j source_i (0 : Int))) (dest_i)))
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth j source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)
|--
  EX dest_h_2 : (List Int), EX dest_i_2 : (List Int),
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h_2)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i_2)) = ((@Zlength Int) (dest0_i))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= (j + 1)) ” &&
  “ ((j + 1) <= right) ” &&
  “ (right <= count) ” &&
  “ ((output + 1) = ((left + (i - left)) + ((j + 1) - middle))) ” &&
  “ (left <= (output + 1)) ” &&
  “ ((output + 1) <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h_2 dest_i_2 left middle right i (j + 1) (output + 1)) ”
  &&  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h_2)
  ** (intArray.full destinationIndex count dest_i_2)
) ∨
(
forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : ((Znth i source_h (0 : Int)) < (Znth j source_h (0 : Int)))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Int) (source_h)) = count)) (PreH5 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH6 : (((@Zlength Int) (dest0_h)) = count)) (PreH7 : (((@Zlength Int) (dest0_i)) = count)) (PreH8 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH9 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left)) + (j - middle)))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  TT && emp 
|--
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i ((@replace_Znth Int) (((left + (i - left)) + (j - middle))) ((Znth j source_h (0 : Int))) (dest_h)) ((@replace_Znth Int) (((left + (i - left)) + (j - middle))) ((Znth j source_i (0 : Int))) (dest_i)) left middle right i (j + 1) (((left + (i - left)) + (j - middle)) + 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((left + (i - left)) + (j - middle))) ((Znth j source_i (0 : Int))) (dest_i)))) = count) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((left + (i - left)) + (j - middle))) ((Znth j source_h (0 : Int))) (dest_h)))) = count) ”
  &&  emp
)

noncomputable def mergeHeightIndexRunsNLogN_entail_wit_2_2_split_goal_1 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : ((Znth i source_h (0 : Int)) < (Znth j source_h (0 : Int)))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Int) (source_h)) = count)) (PreH5 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH6 : (((@Zlength Int) (dest0_h)) = count)) (PreH7 : (((@Zlength Int) (dest0_i)) = count)) (PreH8 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH9 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left)) + (j - middle)))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (MergePrefixStateNLogN source_h source_i dest0_h dest0_i ((@replace_Znth Int) (((left + (i - left)) + (j - middle))) ((Znth j source_h (0 : Int))) (dest_h)) ((@replace_Znth Int) (((left + (i - left)) + (j - middle))) ((Znth j source_i (0 : Int))) (dest_i)) left middle right i (j + 1) (((left + (i - left)) + (j - middle)) + 1))

noncomputable def mergeHeightIndexRunsNLogN_entail_wit_2_2_split_goal_2 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : ((Znth i source_h (0 : Int)) < (Znth j source_h (0 : Int)))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Int) (source_h)) = count)) (PreH5 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH6 : (((@Zlength Int) (dest0_h)) = count)) (PreH7 : (((@Zlength Int) (dest0_i)) = count)) (PreH8 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH9 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left)) + (j - middle)))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (((@Zlength Int) (((@replace_Znth Int) (((left + (i - left)) + (j - middle))) ((Znth j source_i (0 : Int))) (dest_i)))) = count)

noncomputable def mergeHeightIndexRunsNLogN_entail_wit_2_2_split_goal_3 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : ((Znth i source_h (0 : Int)) < (Znth j source_h (0 : Int)))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Int) (source_h)) = count)) (PreH5 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH6 : (((@Zlength Int) (dest0_h)) = count)) (PreH7 : (((@Zlength Int) (dest0_i)) = count)) (PreH8 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH9 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left)) + (j - middle)))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (((@Zlength Int) (((@replace_Znth Int) (((left + (i - left)) + (j - middle))) ((Znth j source_h (0 : Int))) (dest_h)))) = count)

noncomputable def mergeHeightIndexRunsNLogN_entail_wit_3_1 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : (i >= middle)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= right)) (PreH13 : (right <= count)) (PreH14 : (output = ((left + (i - left)) + (j - middle)))) (PreH15 : (left <= output)) (PreH16 : (output <= right)) (PreH17 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h)
  ** (intArray.full destinationIndex count dest_i)
|--
  (EX dest_h_2 : (List Int), EX dest_i_2 : (List Int),
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h_2)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i_2)) = ((@Zlength Int) (dest0_i))) ” &&
  “ (i = middle) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ (output = ((left + (i - left)) + (j - middle))) ” &&
  “ (left <= output) ” &&
  “ (output <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h_2 dest_i_2 left middle right i j output) ”
  &&  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h_2)
  ** (intArray.full destinationIndex count dest_i_2))
  ||
  (EX dest_h_2 : (List Int), EX dest_i_2 : (List Int),
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h_2)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i_2)) = ((@Zlength Int) (dest0_i))) ” &&
  “ (j = right) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ (output = ((left + (i - left)) + (j - middle))) ” &&
  “ (left <= output) ” &&
  “ (output <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h_2 dest_i_2 left middle right i j output) ”
  &&  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h_2)
  ** (intArray.full destinationIndex count dest_i_2))

noncomputable def mergeHeightIndexRunsNLogN_entail_wit_3_2 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : (j >= right)) (PreH2 : (i < middle)) (PreH3 : (((@Zlength Int) (source_h)) = count)) (PreH4 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH5 : (((@Zlength Int) (dest0_h)) = count)) (PreH6 : (((@Zlength Int) (dest0_i)) = count)) (PreH7 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH8 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h)
  ** (intArray.full destinationIndex count dest_i)
|--
  EX dest_h_2 : (List Int), EX dest_i_2 : (List Int),
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h_2)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i_2)) = ((@Zlength Int) (dest0_i))) ” &&
  “ (j = right) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ (output = ((left + (i - left)) + (j - middle))) ” &&
  “ (left <= output) ” &&
  “ (output <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h_2 dest_i_2 left middle right i j output) ”
  &&  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h_2)
  ** (intArray.full destinationIndex count dest_i_2)

noncomputable def mergeHeightIndexRunsNLogN_entail_wit_4 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (j : Int) (i : Int) (output : Int) ,
forall (PreH1 : (i < middle)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : (j = right)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full destinationIndex count ((@replace_Znth Int) (output) ((Znth i source_i (0 : Int))) (dest_i)))
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth i source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)
|--
  (EX dest_h_2 : (List Int), EX dest_i_2 : (List Int),
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h_2)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i_2)) = ((@Zlength Int) (dest0_i))) ” &&
  “ ((i + 1) = middle) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= (i + 1)) ” &&
  “ ((i + 1) <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ ((output + 1) = ((left + ((i + 1) - left)) + (j - middle))) ” &&
  “ (left <= (output + 1)) ” &&
  “ ((output + 1) <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h_2 dest_i_2 left middle right (i + 1) j (output + 1)) ”
  &&  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h_2)
  ** (intArray.full destinationIndex count dest_i_2))
  ||
  (EX dest_h_2 : (List Int), EX dest_i_2 : (List Int),
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h_2)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i_2)) = ((@Zlength Int) (dest0_i))) ” &&
  “ (j = right) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= (i + 1)) ” &&
  “ ((i + 1) <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ ((output + 1) = ((left + ((i + 1) - left)) + (j - middle))) ” &&
  “ (left <= (output + 1)) ” &&
  “ ((output + 1) <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h_2 dest_i_2 left middle right (i + 1) j (output + 1)) ”
  &&  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h_2)
  ** (intArray.full destinationIndex count dest_i_2))

noncomputable def mergeHeightIndexRunsNLogN_entail_wit_5_1 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : (i >= middle)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h)
  ** (intArray.full destinationIndex count dest_i)
|--
  EX dest_h_2 : (List Int), EX dest_i_2 : (List Int),
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h_2)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i_2)) = ((@Zlength Int) (dest0_i))) ” &&
  “ (i = middle) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ (output = ((left + (i - left)) + (j - middle))) ” &&
  “ (left <= output) ” &&
  “ (output <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h_2 dest_i_2 left middle right i j output) ”
  &&  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h_2)
  ** (intArray.full destinationIndex count dest_i_2)

noncomputable def mergeHeightIndexRunsNLogN_entail_wit_5_2 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (j : Int) (i : Int) (output : Int) ,
forall (PreH1 : (i >= middle)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : (j = right)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h)
  ** (intArray.full destinationIndex count dest_i)
|--
  EX dest_h_2 : (List Int), EX dest_i_2 : (List Int),
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h_2)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i_2)) = ((@Zlength Int) (dest0_i))) ” &&
  “ (i = middle) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ (output = ((left + (i - left)) + (j - middle))) ” &&
  “ (left <= output) ” &&
  “ (output <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h_2 dest_i_2 left middle right i j output) ”
  &&  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h_2)
  ** (intArray.full destinationIndex count dest_i_2)

noncomputable def mergeHeightIndexRunsNLogN_entail_wit_6 : Prop :=
  (
forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : (j < right)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full destinationIndex count ((@replace_Znth Int) (output) ((Znth j source_i (0 : Int))) (dest_i)))
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth j source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)
|--
  EX dest_h_2 : (List Int), EX dest_i_2 : (List Int),
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h_2)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i_2)) = ((@Zlength Int) (dest0_i))) ” &&
  “ (i = middle) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= (j + 1)) ” &&
  “ ((j + 1) <= right) ” &&
  “ (right <= count) ” &&
  “ ((output + 1) = ((left + (i - left)) + ((j + 1) - middle))) ” &&
  “ (left <= (output + 1)) ” &&
  “ ((output + 1) <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h_2 dest_i_2 left middle right i (j + 1) (output + 1)) ”
  &&  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h_2)
  ** (intArray.full destinationIndex count dest_i_2)
) ∨
(
forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : (j < right)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  TT && emp 
|--
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i ((@replace_Znth Int) (((left + (i - left)) + (j - middle))) ((Znth j source_h (0 : Int))) (dest_h)) ((@replace_Znth Int) (((left + (i - left)) + (j - middle))) ((Znth j source_i (0 : Int))) (dest_i)) left middle right middle (j + 1) (((left + (i - left)) + (j - middle)) + 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((left + (i - left)) + (j - middle))) ((Znth j source_i (0 : Int))) (dest_i)))) = count) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((left + (i - left)) + (j - middle))) ((Znth j source_h (0 : Int))) (dest_h)))) = count) ”
  &&  emp
)

noncomputable def mergeHeightIndexRunsNLogN_entail_wit_6_split_goal_1 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : (j < right)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (MergePrefixStateNLogN source_h source_i dest0_h dest0_i ((@replace_Znth Int) (((left + (i - left)) + (j - middle))) ((Znth j source_h (0 : Int))) (dest_h)) ((@replace_Znth Int) (((left + (i - left)) + (j - middle))) ((Znth j source_i (0 : Int))) (dest_i)) left middle right middle (j + 1) (((left + (i - left)) + (j - middle)) + 1))

noncomputable def mergeHeightIndexRunsNLogN_entail_wit_6_split_goal_2 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : (j < right)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (((@Zlength Int) (((@replace_Znth Int) (((left + (i - left)) + (j - middle))) ((Znth j source_i (0 : Int))) (dest_i)))) = count)

noncomputable def mergeHeightIndexRunsNLogN_entail_wit_6_split_goal_3 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : (j < right)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (((@Zlength Int) (((@replace_Znth Int) (((left + (i - left)) + (j - middle))) ((Znth j source_h (0 : Int))) (dest_h)))) = count)

noncomputable def mergeHeightIndexRunsNLogN_return_wit_1 : Prop :=
  (
forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : (j >= right)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h)
  ** (intArray.full destinationIndex count dest_i)
|--
  EX dest_h_2 : (List Int), EX dest_i_2 : (List Int),
  “ (HeightIndexRangeMergeResultNLogN source_h source_i dest0_h dest0_i dest_h_2 dest_i_2 left middle right) ”
  &&  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h_2)
  ** (intArray.full destinationIndex count dest_i_2)
) ∨
(
forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : (j >= right)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  TT && emp 
|--
  “ (HeightIndexRangeMergeResultNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right) ”
  &&  emp
)

noncomputable def mergeHeightIndexRunsNLogN_return_wit_1_split_goal_1 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : (j >= right)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (HeightIndexRangeMergeResultNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right)

noncomputable def mergeHeightIndexRunsNLogN_partial_solve_wit_1 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : (j < right)) (PreH2 : (i < middle)) (PreH3 : (((@Zlength Int) (source_h)) = count)) (PreH4 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH5 : (((@Zlength Int) (dest0_h)) = count)) (PreH6 : (((@Zlength Int) (dest0_i)) = count)) (PreH7 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH8 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h)
  ** (intArray.full destinationIndex count dest_i)
|--
  “ (j < right) ” &&
  “ (i < middle) ” &&
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ (output = ((left + (i - left)) + (j - middle))) ” &&
  “ (left <= output) ” &&
  “ (output <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output) ”
  &&  (((sourceHeight + (i * sizeof(INT)))) # Int |-> ((Znth i source_h (0 : Int))))
  ** (intArray.missing_i sourceHeight i (0 : Int) count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h)
  ** (intArray.full destinationIndex count dest_i)

noncomputable def mergeHeightIndexRunsNLogN_partial_solve_wit_2 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : (j < right)) (PreH2 : (i < middle)) (PreH3 : (((@Zlength Int) (source_h)) = count)) (PreH4 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH5 : (((@Zlength Int) (dest0_h)) = count)) (PreH6 : (((@Zlength Int) (dest0_i)) = count)) (PreH7 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH8 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h)
  ** (intArray.full destinationIndex count dest_i)
|--
  “ (j < right) ” &&
  “ (i < middle) ” &&
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ (output = ((left + (i - left)) + (j - middle))) ” &&
  “ (left <= output) ” &&
  “ (output <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output) ”
  &&  (((sourceHeight + (j * sizeof(INT)))) # Int |-> ((Znth j source_h (0 : Int))))
  ** (intArray.missing_i sourceHeight j (0 : Int) count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h)
  ** (intArray.full destinationIndex count dest_i)

noncomputable def mergeHeightIndexRunsNLogN_partial_solve_wit_3 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : ((Znth i source_h (0 : Int)) >= (Znth j source_h (0 : Int)))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Int) (source_h)) = count)) (PreH5 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH6 : (((@Zlength Int) (dest0_h)) = count)) (PreH7 : (((@Zlength Int) (dest0_i)) = count)) (PreH8 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH9 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left)) + (j - middle)))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h)
  ** (intArray.full destinationIndex count dest_i)
|--
  “ ((Znth i source_h (0 : Int)) >= (Znth j source_h (0 : Int))) ” &&
  “ (j < right) ” &&
  “ (i < middle) ” &&
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ (output = ((left + (i - left)) + (j - middle))) ” &&
  “ (left <= output) ” &&
  “ (output <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output) ”
  &&  (((sourceHeight + (i * sizeof(INT)))) # Int |-> ((Znth i source_h (0 : Int))))
  ** (intArray.missing_i sourceHeight i (0 : Int) count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h)
  ** (intArray.full destinationIndex count dest_i)

noncomputable def mergeHeightIndexRunsNLogN_partial_solve_wit_4 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : ((Znth i source_h (0 : Int)) >= (Znth j source_h (0 : Int)))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Int) (source_h)) = count)) (PreH5 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH6 : (((@Zlength Int) (dest0_h)) = count)) (PreH7 : (((@Zlength Int) (dest0_i)) = count)) (PreH8 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH9 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left)) + (j - middle)))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h)
  ** (intArray.full destinationIndex count dest_i)
|--
  “ ((Znth i source_h (0 : Int)) >= (Znth j source_h (0 : Int))) ” &&
  “ (j < right) ” &&
  “ (i < middle) ” &&
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ (output = ((left + (i - left)) + (j - middle))) ” &&
  “ (left <= output) ” &&
  “ (output <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output) ”
  &&  (((destinationHeight + (output * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i destinationHeight output (0 : Int) count dest_h)
  ** (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationIndex count dest_i)

noncomputable def mergeHeightIndexRunsNLogN_partial_solve_wit_5 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : ((Znth i source_h (0 : Int)) >= (Znth j source_h (0 : Int)))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Int) (source_h)) = count)) (PreH5 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH6 : (((@Zlength Int) (dest0_h)) = count)) (PreH7 : (((@Zlength Int) (dest0_i)) = count)) (PreH8 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH9 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left)) + (j - middle)))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth i source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationIndex count dest_i)
|--
  “ ((Znth i source_h (0 : Int)) >= (Znth j source_h (0 : Int))) ” &&
  “ (j < right) ” &&
  “ (i < middle) ” &&
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ (output = ((left + (i - left)) + (j - middle))) ” &&
  “ (left <= output) ” &&
  “ (output <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output) ”
  &&  (((sourceIndex + (i * sizeof(INT)))) # Int |-> ((Znth i source_i (0 : Int))))
  ** (intArray.missing_i sourceIndex i (0 : Int) count source_i)
  ** (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth i source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)
  ** (intArray.full destinationIndex count dest_i)

noncomputable def mergeHeightIndexRunsNLogN_partial_solve_wit_6 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : ((Znth i source_h (0 : Int)) >= (Znth j source_h (0 : Int)))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Int) (source_h)) = count)) (PreH5 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH6 : (((@Zlength Int) (dest0_h)) = count)) (PreH7 : (((@Zlength Int) (dest0_i)) = count)) (PreH8 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH9 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left)) + (j - middle)))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth i source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)
  ** (intArray.full destinationIndex count dest_i)
|--
  “ ((Znth i source_h (0 : Int)) >= (Znth j source_h (0 : Int))) ” &&
  “ (j < right) ” &&
  “ (i < middle) ” &&
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ (output = ((left + (i - left)) + (j - middle))) ” &&
  “ (left <= output) ” &&
  “ (output <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output) ”
  &&  (((destinationIndex + (output * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i destinationIndex output (0 : Int) count dest_i)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth i source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)

noncomputable def mergeHeightIndexRunsNLogN_partial_solve_wit_7 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : ((Znth i source_h (0 : Int)) < (Znth j source_h (0 : Int)))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Int) (source_h)) = count)) (PreH5 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH6 : (((@Zlength Int) (dest0_h)) = count)) (PreH7 : (((@Zlength Int) (dest0_i)) = count)) (PreH8 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH9 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left)) + (j - middle)))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h)
  ** (intArray.full destinationIndex count dest_i)
|--
  “ ((Znth i source_h (0 : Int)) < (Znth j source_h (0 : Int))) ” &&
  “ (j < right) ” &&
  “ (i < middle) ” &&
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ (output = ((left + (i - left)) + (j - middle))) ” &&
  “ (left <= output) ” &&
  “ (output <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output) ”
  &&  (((sourceHeight + (j * sizeof(INT)))) # Int |-> ((Znth j source_h (0 : Int))))
  ** (intArray.missing_i sourceHeight j (0 : Int) count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h)
  ** (intArray.full destinationIndex count dest_i)

noncomputable def mergeHeightIndexRunsNLogN_partial_solve_wit_8 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : ((Znth i source_h (0 : Int)) < (Znth j source_h (0 : Int)))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Int) (source_h)) = count)) (PreH5 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH6 : (((@Zlength Int) (dest0_h)) = count)) (PreH7 : (((@Zlength Int) (dest0_i)) = count)) (PreH8 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH9 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left)) + (j - middle)))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h)
  ** (intArray.full destinationIndex count dest_i)
|--
  “ ((Znth i source_h (0 : Int)) < (Znth j source_h (0 : Int))) ” &&
  “ (j < right) ” &&
  “ (i < middle) ” &&
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ (output = ((left + (i - left)) + (j - middle))) ” &&
  “ (left <= output) ” &&
  “ (output <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output) ”
  &&  (((destinationHeight + (output * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i destinationHeight output (0 : Int) count dest_h)
  ** (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationIndex count dest_i)

noncomputable def mergeHeightIndexRunsNLogN_partial_solve_wit_9 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : ((Znth i source_h (0 : Int)) < (Znth j source_h (0 : Int)))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Int) (source_h)) = count)) (PreH5 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH6 : (((@Zlength Int) (dest0_h)) = count)) (PreH7 : (((@Zlength Int) (dest0_i)) = count)) (PreH8 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH9 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left)) + (j - middle)))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth j source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationIndex count dest_i)
|--
  “ ((Znth i source_h (0 : Int)) < (Znth j source_h (0 : Int))) ” &&
  “ (j < right) ” &&
  “ (i < middle) ” &&
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ (output = ((left + (i - left)) + (j - middle))) ” &&
  “ (left <= output) ” &&
  “ (output <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output) ”
  &&  (((sourceIndex + (j * sizeof(INT)))) # Int |-> ((Znth j source_i (0 : Int))))
  ** (intArray.missing_i sourceIndex j (0 : Int) count source_i)
  ** (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth j source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)
  ** (intArray.full destinationIndex count dest_i)

noncomputable def mergeHeightIndexRunsNLogN_partial_solve_wit_10 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : ((Znth i source_h (0 : Int)) < (Znth j source_h (0 : Int)))) (PreH2 : (j < right)) (PreH3 : (i < middle)) (PreH4 : (((@Zlength Int) (source_h)) = count)) (PreH5 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH6 : (((@Zlength Int) (dest0_h)) = count)) (PreH7 : (((@Zlength Int) (dest0_i)) = count)) (PreH8 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH9 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= i)) (PreH12 : (i <= middle)) (PreH13 : (middle <= j)) (PreH14 : (j <= right)) (PreH15 : (right <= count)) (PreH16 : (output = ((left + (i - left)) + (j - middle)))) (PreH17 : (left <= output)) (PreH18 : (output <= right)) (PreH19 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth j source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)
  ** (intArray.full destinationIndex count dest_i)
|--
  “ ((Znth i source_h (0 : Int)) < (Znth j source_h (0 : Int))) ” &&
  “ (j < right) ” &&
  “ (i < middle) ” &&
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ (output = ((left + (i - left)) + (j - middle))) ” &&
  “ (left <= output) ” &&
  “ (output <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output) ”
  &&  (((destinationIndex + (output * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i destinationIndex output (0 : Int) count dest_i)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth j source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)

noncomputable def mergeHeightIndexRunsNLogN_partial_solve_wit_11 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (j : Int) (i : Int) (output : Int) ,
forall (PreH1 : (i < middle)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : (j = right)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h)
  ** (intArray.full destinationIndex count dest_i)
|--
  “ (i < middle) ” &&
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i))) ” &&
  “ (j = right) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ (output = ((left + (i - left)) + (j - middle))) ” &&
  “ (left <= output) ” &&
  “ (output <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output) ”
  &&  (((sourceHeight + (i * sizeof(INT)))) # Int |-> ((Znth i source_h (0 : Int))))
  ** (intArray.missing_i sourceHeight i (0 : Int) count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h)
  ** (intArray.full destinationIndex count dest_i)

noncomputable def mergeHeightIndexRunsNLogN_partial_solve_wit_12 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (j : Int) (i : Int) (output : Int) ,
forall (PreH1 : (i < middle)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : (j = right)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h)
  ** (intArray.full destinationIndex count dest_i)
|--
  “ (i < middle) ” &&
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i))) ” &&
  “ (j = right) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ (output = ((left + (i - left)) + (j - middle))) ” &&
  “ (left <= output) ” &&
  “ (output <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output) ”
  &&  (((destinationHeight + (output * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i destinationHeight output (0 : Int) count dest_h)
  ** (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationIndex count dest_i)

noncomputable def mergeHeightIndexRunsNLogN_partial_solve_wit_13 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (j : Int) (i : Int) (output : Int) ,
forall (PreH1 : (i < middle)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : (j = right)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth i source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationIndex count dest_i)
|--
  “ (i < middle) ” &&
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i))) ” &&
  “ (j = right) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ (output = ((left + (i - left)) + (j - middle))) ” &&
  “ (left <= output) ” &&
  “ (output <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output) ”
  &&  (((sourceIndex + (i * sizeof(INT)))) # Int |-> ((Znth i source_i (0 : Int))))
  ** (intArray.missing_i sourceIndex i (0 : Int) count source_i)
  ** (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth i source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)
  ** (intArray.full destinationIndex count dest_i)

noncomputable def mergeHeightIndexRunsNLogN_partial_solve_wit_14 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (j : Int) (i : Int) (output : Int) ,
forall (PreH1 : (i < middle)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : (j = right)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth i source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)
  ** (intArray.full destinationIndex count dest_i)
|--
  “ (i < middle) ” &&
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i))) ” &&
  “ (j = right) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ (output = ((left + (i - left)) + (j - middle))) ” &&
  “ (left <= output) ” &&
  “ (output <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output) ”
  &&  (((destinationIndex + (output * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i destinationIndex output (0 : Int) count dest_i)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth i source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)

noncomputable def mergeHeightIndexRunsNLogN_partial_solve_wit_15 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : (j < right)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h)
  ** (intArray.full destinationIndex count dest_i)
|--
  “ (j < right) ” &&
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i))) ” &&
  “ (i = middle) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ (output = ((left + (i - left)) + (j - middle))) ” &&
  “ (left <= output) ” &&
  “ (output <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output) ”
  &&  (((sourceHeight + (j * sizeof(INT)))) # Int |-> ((Znth j source_h (0 : Int))))
  ** (intArray.missing_i sourceHeight j (0 : Int) count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h)
  ** (intArray.full destinationIndex count dest_i)

noncomputable def mergeHeightIndexRunsNLogN_partial_solve_wit_16 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : (j < right)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h)
  ** (intArray.full destinationIndex count dest_i)
|--
  “ (j < right) ” &&
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i))) ” &&
  “ (i = middle) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ (output = ((left + (i - left)) + (j - middle))) ” &&
  “ (left <= output) ” &&
  “ (output <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output) ”
  &&  (((destinationHeight + (output * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i destinationHeight output (0 : Int) count dest_h)
  ** (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationIndex count dest_i)

noncomputable def mergeHeightIndexRunsNLogN_partial_solve_wit_17 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : (j < right)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth j source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationIndex count dest_i)
|--
  “ (j < right) ” &&
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i))) ” &&
  “ (i = middle) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ (output = ((left + (i - left)) + (j - middle))) ” &&
  “ (left <= output) ” &&
  “ (output <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output) ”
  &&  (((sourceIndex + (j * sizeof(INT)))) # Int |-> ((Znth j source_i (0 : Int))))
  ** (intArray.missing_i sourceIndex j (0 : Int) count source_i)
  ** (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth j source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)
  ** (intArray.full destinationIndex count dest_i)

noncomputable def mergeHeightIndexRunsNLogN_partial_solve_wit_18 : Prop :=
  forall (source_h : (List Int)) (source_i : (List Int)) (dest0_h : (List Int)) (dest0_i : (List Int)) (sourceHeight : Int) (sourceIndex : Int) (destinationHeight : Int) (destinationIndex : Int) (count : Int) (left : Int) (middle : Int) (right : Int) (dest_h : (List Int)) (dest_i : (List Int)) (i : Int) (j : Int) (output : Int) ,
forall (PreH1 : (j < right)) (PreH2 : (((@Zlength Int) (source_h)) = count)) (PreH3 : (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h)))) (PreH4 : (((@Zlength Int) (dest0_h)) = count)) (PreH5 : (((@Zlength Int) (dest0_i)) = count)) (PreH6 : (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h)))) (PreH7 : (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i)))) (PreH8 : (i = middle)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= i)) (PreH11 : (i <= middle)) (PreH12 : (middle <= j)) (PreH13 : (j <= right)) (PreH14 : (right <= count)) (PreH15 : (output = ((left + (i - left)) + (j - middle)))) (PreH16 : (left <= output)) (PreH17 : (output <= right)) (PreH18 : (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output)) ,
  (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth j source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)
  ** (intArray.full destinationIndex count dest_i)
|--
  “ (j < right) ” &&
  “ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = ((@Zlength Int) (source_h))) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ (((@Zlength Int) (dest_h)) = ((@Zlength Int) (dest0_h))) ” &&
  “ (((@Zlength Int) (dest_i)) = ((@Zlength Int) (dest0_i))) ” &&
  “ (i = middle) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= i) ” &&
  “ (i <= middle) ” &&
  “ (middle <= j) ” &&
  “ (j <= right) ” &&
  “ (right <= count) ” &&
  “ (output = ((left + (i - left)) + (j - middle))) ” &&
  “ (left <= output) ” &&
  “ (output <= right) ” &&
  “ (MergePrefixStateNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right i j output) ”
  &&  (((destinationIndex + (output * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i destinationIndex output (0 : Int) count dest_i)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count ((@replace_Znth Int) (output) ((Znth j source_h (0 : Int))) (dest_h)))
  ** (intArray.full sourceHeight count source_h)

noncomputable def sortHeightIndexRangeNLogN_safety_wit_1 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) ,
forall (PreH1 : (((@Zlength Int) (work0_h)) = count)) (PreH2 : (((@Zlength Int) (work0_i)) = count)) (PreH3 : (((@Zlength Int) (buffer0_h)) = count)) (PreH4 : (((@Zlength Int) (buffer0_i)) = count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : (left <= right)) (PreH7 : (right <= count)) (PreH8 : (count <= 100000)) ,
  ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full workHeight count work0_h)
  ** (intArray.full workIndex count work0_i)
  ** (intArray.full bufferHeight count buffer0_h)
  ** (intArray.full bufferIndex count buffer0_i)
|--
  “ ((right - left) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (right - left)) ”

noncomputable def sortHeightIndexRangeNLogN_safety_wit_2 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) ,
forall (PreH1 : (((@Zlength Int) (work0_h)) = count)) (PreH2 : (((@Zlength Int) (work0_i)) = count)) (PreH3 : (((@Zlength Int) (buffer0_h)) = count)) (PreH4 : (((@Zlength Int) (buffer0_i)) = count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : (left <= right)) (PreH7 : (right <= count)) (PreH8 : (count <= 100000)) ,
  ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full workHeight count work0_h)
  ** (intArray.full workIndex count work0_i)
  ** (intArray.full bufferHeight count buffer0_h)
  ** (intArray.full bufferIndex count buffer0_i)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sortHeightIndexRangeNLogN_safety_wit_3 : Prop :=
  (
forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((right - left) > 1)) (PreH2 : (((@Zlength Int) (work0_h)) = count)) (PreH3 : (((@Zlength Int) (work0_i)) = count)) (PreH4 : (((@Zlength Int) (buffer0_h)) = count)) (PreH5 : (((@Zlength Int) (buffer0_i)) = count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right <= count)) (PreH9 : (count <= 100000)) ,
  ((( &( "middle" ) )) # Int |->_)
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full workHeight count work0_h)
  ** (intArray.full workIndex count work0_i)
  ** (intArray.full bufferHeight count buffer0_h)
  ** (intArray.full bufferIndex count buffer0_i)
|--
  “ ((left + (Z.quot (right - left) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + (Z.quot (right - left) 2))) ”
) ∨
(
forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((right - left) > 1)) (PreH2 : (((@Zlength Int) (work0_h)) = count)) (PreH3 : (((@Zlength Int) (work0_i)) = count)) (PreH4 : (((@Zlength Int) (buffer0_h)) = count)) (PreH5 : (((@Zlength Int) (buffer0_i)) = count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right <= count)) (PreH9 : (count <= 100000)) ,
  ((( &( "middle" ) )) # Int |->_)
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full workHeight count work0_h)
  ** (intArray.full workIndex count work0_i)
  ** (intArray.full bufferHeight count buffer0_h)
  ** (intArray.full bufferIndex count buffer0_i)
|--
  “ ((left + (Z.quot (right - left) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + (Z.quot (right - left) 2))) ”
)

noncomputable def sortHeightIndexRangeNLogN_safety_wit_3_split_goal_1 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((right - left) > 1)) (PreH2 : (((@Zlength Int) (work0_h)) = count)) (PreH3 : (((@Zlength Int) (work0_i)) = count)) (PreH4 : (((@Zlength Int) (buffer0_h)) = count)) (PreH5 : (((@Zlength Int) (buffer0_i)) = count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right <= count)) (PreH9 : (count <= 100000)) ,
  ((( &( "middle" ) )) # Int |->_)
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full workHeight count work0_h)
  ** (intArray.full workIndex count work0_i)
  ** (intArray.full bufferHeight count buffer0_h)
  ** (intArray.full bufferIndex count buffer0_i)
|--
  “ ((left + (Z.quot (right - left) 2)) <= INT_MAX) ”

noncomputable def sortHeightIndexRangeNLogN_safety_wit_3_split_goal_2 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((right - left) > 1)) (PreH2 : (((@Zlength Int) (work0_h)) = count)) (PreH3 : (((@Zlength Int) (work0_i)) = count)) (PreH4 : (((@Zlength Int) (buffer0_h)) = count)) (PreH5 : (((@Zlength Int) (buffer0_i)) = count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right <= count)) (PreH9 : (count <= 100000)) ,
  ((( &( "middle" ) )) # Int |->_)
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full workHeight count work0_h)
  ** (intArray.full workIndex count work0_i)
  ** (intArray.full bufferHeight count buffer0_h)
  ** (intArray.full bufferIndex count buffer0_i)
|--
  “ ((INT_MIN) <= (left + (Z.quot (right - left) 2))) ”

noncomputable def sortHeightIndexRangeNLogN_safety_wit_4 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((right - left) > 1)) (PreH2 : (((@Zlength Int) (work0_h)) = count)) (PreH3 : (((@Zlength Int) (work0_i)) = count)) (PreH4 : (((@Zlength Int) (buffer0_h)) = count)) (PreH5 : (((@Zlength Int) (buffer0_i)) = count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right <= count)) (PreH9 : (count <= 100000)) ,
  ((( &( "middle" ) )) # Int |->_)
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full workHeight count work0_h)
  ** (intArray.full workIndex count work0_i)
  ** (intArray.full bufferHeight count buffer0_h)
  ** (intArray.full bufferIndex count buffer0_i)
|--
  “ (((right - left) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def sortHeightIndexRangeNLogN_safety_wit_5 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((right - left) > 1)) (PreH2 : (((@Zlength Int) (work0_h)) = count)) (PreH3 : (((@Zlength Int) (work0_i)) = count)) (PreH4 : (((@Zlength Int) (buffer0_h)) = count)) (PreH5 : (((@Zlength Int) (buffer0_i)) = count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right <= count)) (PreH9 : (count <= 100000)) ,
  ((( &( "middle" ) )) # Int |->_)
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full workHeight count work0_h)
  ** (intArray.full workIndex count work0_i)
  ** (intArray.full bufferHeight count buffer0_h)
  ** (intArray.full bufferIndex count buffer0_i)
|--
  “ ((right - left) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (right - left)) ”

noncomputable def sortHeightIndexRangeNLogN_safety_wit_6 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((right - left) > 1)) (PreH2 : (((@Zlength Int) (work0_h)) = count)) (PreH3 : (((@Zlength Int) (work0_i)) = count)) (PreH4 : (((@Zlength Int) (buffer0_h)) = count)) (PreH5 : (((@Zlength Int) (buffer0_i)) = count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right <= count)) (PreH9 : (count <= 100000)) ,
  ((( &( "middle" ) )) # Int |->_)
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full workHeight count work0_h)
  ** (intArray.full workIndex count work0_i)
  ** (intArray.full bufferHeight count buffer0_h)
  ** (intArray.full bufferIndex count buffer0_i)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def sortHeightIndexRangeNLogN_safety_wit_7 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_mid_h : (List Int)) (work_mid_i : (List Int)) (work_h : (List Int)) (work_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (work_h1 : (List Int)) (work_i1 : (List Int)) (middle : Int) (k : Int) ,
forall (PreH1 : (k < right)) (PreH2 : (count <= 100000)) (PreH3 : (left < middle)) (PreH4 : (middle < right)) (PreH5 : (((@Zlength Int) (work_mid_h)) = count)) (PreH6 : (((@Zlength Int) (work_mid_i)) = count)) (PreH7 : (((@Zlength Int) (work_h)) = count)) (PreH8 : (((@Zlength Int) (work_i)) = count)) (PreH9 : (((@Zlength Int) (work_h1)) = count)) (PreH10 : (((@Zlength Int) (work_i1)) = count)) (PreH11 : (((@Zlength Int) (buffer_h)) = count)) (PreH12 : (((@Zlength Int) (buffer_i)) = count)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left <= k)) (PreH15 : (k <= right)) (PreH16 : (right <= count)) (PreH17 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle)) (PreH18 : (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right)) (PreH19 : (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right)) (PreH20 : (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k)) ,
  (intArray.full workIndex count ((@replace_Znth Int) (k) ((Znth k buffer_i (0 : Int))) (work_i1)))
  ** (intArray.full bufferIndex count buffer_i)
  ** (intArray.full workHeight count ((@replace_Znth Int) (k) ((Znth k buffer_h (0 : Int))) (work_h1)))
  ** (intArray.full bufferHeight count buffer_h)
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "middle" ) )) # Int |-> (middle))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def sortHeightIndexRangeNLogN_entail_wit_1 : Prop :=
  (
forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_h : (List Int)) (work_i : (List Int)) (work_h_2 : (List Int)) (work_i_2 : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (dest_h : (List Int)) (dest_i : (List Int)) ,
forall (PreH1 : (HeightIndexRangeMergeResultNLogN work_h_2 work_i_2 buffer_h buffer_i dest_h dest_i left (left + (Z.quot (right - left) 2)) right)) (PreH2 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + (Z.quot (right - left) 2)) right)) (PreH3 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + (Z.quot (right - left) 2)))) (PreH4 : ((right - left) > 1)) (PreH5 : (((@Zlength Int) (work0_h)) = count)) (PreH6 : (((@Zlength Int) (work0_i)) = count)) (PreH7 : (((@Zlength Int) (buffer0_h)) = count)) (PreH8 : (((@Zlength Int) (buffer0_i)) = count)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= right)) (PreH11 : (right <= count)) (PreH12 : (count <= 100000)) ,
  (intArray.full workHeight count work_h_2)
  ** (intArray.full workIndex count work_i_2)
  ** (intArray.full bufferHeight count dest_h)
  ** (intArray.full bufferIndex count dest_i)
|--
  EX work_mid_h : (List Int), EX work_mid_i : (List Int), EX work_h_3 : (List Int), EX work_i_3 : (List Int), EX buffer0_h_2 : (List Int), EX buffer0_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int), EX work_h1 : (List Int), EX work_i1 : (List Int),
  “ (count <= 100000) ” &&
  “ (left < (left + (Z.quot (right - left) 2))) ” &&
  “ ((left + (Z.quot (right - left) 2)) < right) ” &&
  “ (((@Zlength Int) (work_mid_h)) = count) ” &&
  “ (((@Zlength Int) (work_mid_i)) = count) ” &&
  “ (((@Zlength Int) (work_h_3)) = count) ” &&
  “ (((@Zlength Int) (work_i_3)) = count) ” &&
  “ (((@Zlength Int) (work_h1)) = count) ” &&
  “ (((@Zlength Int) (work_i1)) = count) ” &&
  “ (((@Zlength Int) (buffer_h_2)) = count) ” &&
  “ (((@Zlength Int) (buffer_i_2)) = count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= left) ” &&
  “ (left <= right) ” &&
  “ (right <= count) ” &&
  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left (left + (Z.quot (right - left) 2))) ” &&
  “ (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h_3 work_i_3 (left + (Z.quot (right - left) 2)) right) ” &&
  “ (HeightIndexRangeMergeResultNLogN work_h_3 work_i_3 buffer0_h_2 buffer0_i_2 buffer_h_2 buffer_i_2 left (left + (Z.quot (right - left) 2)) right) ” &&
  “ (CopyHeightIndexPrefixNLogN buffer_h_2 buffer_i_2 work_h_3 work_i_3 work_h1 work_i1 left right left) ”
  &&  (intArray.full workHeight count work_h1)
  ** (intArray.full workIndex count work_i1)
  ** (intArray.full bufferHeight count buffer_h_2)
  ** (intArray.full bufferIndex count buffer_i_2)
) ∨
(
forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (count : Int) (left : Int) (right : Int) (work_h : (List Int)) (work_i : (List Int)) (work_h_2 : (List Int)) (work_i_2 : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (dest_h : (List Int)) (dest_i : (List Int)) ,
forall (PreH1 : (HeightIndexRangeMergeResultNLogN work_h_2 work_i_2 buffer_h buffer_i dest_h dest_i left (left + (Z.quot (right - left) 2)) right)) (PreH2 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + (Z.quot (right - left) 2)) right)) (PreH3 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + (Z.quot (right - left) 2)))) (PreH4 : ((right - left) > 1)) (PreH5 : (((@Zlength Int) (work0_h)) = count)) (PreH6 : (((@Zlength Int) (work0_i)) = count)) (PreH7 : (((@Zlength Int) (buffer0_h)) = count)) (PreH8 : (((@Zlength Int) (buffer0_i)) = count)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= right)) (PreH11 : (right <= count)) (PreH12 : (count <= 100000)) ,
  TT && emp 
|--
  EX buffer0_h_2 : (List Int), EX buffer0_i_2 : (List Int),
  “ (left < (left + (Z.quot (right - left) 2))) ” &&
  “ ((left + (Z.quot (right - left) 2)) < right) ” &&
  “ (((@Zlength Int) (work_h_2)) = ((@Zlength Int) (work0_h))) ” &&
  “ (((@Zlength Int) (work_i_2)) = ((@Zlength Int) (work0_h))) ” &&
  “ (((@Zlength Int) (dest_h)) = ((@Zlength Int) (work0_h))) ” &&
  “ (((@Zlength Int) (dest_i)) = ((@Zlength Int) (work0_h))) ” &&
  “ (left <= left) ” &&
  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work0_h work0_h left (left + (Z.quot (right - left) 2))) ” &&
  “ (HeightIndexRangeSortResultNLogN work0_h work0_h work0_h work0_h (left + (Z.quot (right - left) 2)) right) ” &&
  “ (HeightIndexRangeMergeResultNLogN work0_h work0_h buffer0_h_2 buffer0_i_2 dest_h dest_i left (left + (Z.quot (right - left) 2)) right) ” &&
  “ (CopyHeightIndexPrefixNLogN dest_h dest_i work0_h work0_h work_h_2 work_i_2 left right left) ”
  &&  emp
)

noncomputable def sortHeightIndexRangeNLogN_entail_wit_2 : Prop :=
  (
forall (work0_h : (List Int)) (work0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_mid_h : (List Int)) (work_mid_i : (List Int)) (work_h : (List Int)) (work_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (work_h1 : (List Int)) (work_i1 : (List Int)) (middle : Int) (k : Int) ,
forall (PreH1 : (k < right)) (PreH2 : (count <= 100000)) (PreH3 : (left < middle)) (PreH4 : (middle < right)) (PreH5 : (((@Zlength Int) (work_mid_h)) = count)) (PreH6 : (((@Zlength Int) (work_mid_i)) = count)) (PreH7 : (((@Zlength Int) (work_h)) = count)) (PreH8 : (((@Zlength Int) (work_i)) = count)) (PreH9 : (((@Zlength Int) (work_h1)) = count)) (PreH10 : (((@Zlength Int) (work_i1)) = count)) (PreH11 : (((@Zlength Int) (buffer_h)) = count)) (PreH12 : (((@Zlength Int) (buffer_i)) = count)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left <= k)) (PreH15 : (k <= right)) (PreH16 : (right <= count)) (PreH17 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle)) (PreH18 : (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right)) (PreH19 : (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right)) (PreH20 : (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k)) ,
  (intArray.full workIndex count ((@replace_Znth Int) (k) ((Znth k buffer_i (0 : Int))) (work_i1)))
  ** (intArray.full bufferIndex count buffer_i)
  ** (intArray.full workHeight count ((@replace_Znth Int) (k) ((Znth k buffer_h (0 : Int))) (work_h1)))
  ** (intArray.full bufferHeight count buffer_h)
|--
  EX work_mid_h_2 : (List Int), EX work_mid_i_2 : (List Int), EX work_h_2 : (List Int), EX work_i_2 : (List Int), EX buffer0_h_2 : (List Int), EX buffer0_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int), EX work_h1_2 : (List Int), EX work_i1_2 : (List Int),
  “ (count <= 100000) ” &&
  “ (left < middle) ” &&
  “ (middle < right) ” &&
  “ (((@Zlength Int) (work_mid_h_2)) = count) ” &&
  “ (((@Zlength Int) (work_mid_i_2)) = count) ” &&
  “ (((@Zlength Int) (work_h_2)) = count) ” &&
  “ (((@Zlength Int) (work_i_2)) = count) ” &&
  “ (((@Zlength Int) (work_h1_2)) = count) ” &&
  “ (((@Zlength Int) (work_i1_2)) = count) ” &&
  “ (((@Zlength Int) (buffer_h_2)) = count) ” &&
  “ (((@Zlength Int) (buffer_i_2)) = count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= (k + 1)) ” &&
  “ ((k + 1) <= right) ” &&
  “ (right <= count) ” &&
  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h_2 work_mid_i_2 left middle) ” &&
  “ (HeightIndexRangeSortResultNLogN work_mid_h_2 work_mid_i_2 work_h_2 work_i_2 middle right) ” &&
  “ (HeightIndexRangeMergeResultNLogN work_h_2 work_i_2 buffer0_h_2 buffer0_i_2 buffer_h_2 buffer_i_2 left middle right) ” &&
  “ (CopyHeightIndexPrefixNLogN buffer_h_2 buffer_i_2 work_h_2 work_i_2 work_h1_2 work_i1_2 left right (k + 1)) ”
  &&  (intArray.full workHeight count work_h1_2)
  ** (intArray.full workIndex count work_i1_2)
  ** (intArray.full bufferHeight count buffer_h_2)
  ** (intArray.full bufferIndex count buffer_i_2)
) ∨
(
forall (work0_h : (List Int)) (work0_i : (List Int)) (count : Int) (left : Int) (right : Int) (work_mid_h : (List Int)) (work_mid_i : (List Int)) (work_h : (List Int)) (work_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (work_h1 : (List Int)) (work_i1 : (List Int)) (middle : Int) (k : Int) ,
forall (PreH1 : (k < right)) (PreH2 : (count <= 100000)) (PreH3 : (left < middle)) (PreH4 : (middle < right)) (PreH5 : (((@Zlength Int) (work_mid_h)) = count)) (PreH6 : (((@Zlength Int) (work_mid_i)) = count)) (PreH7 : (((@Zlength Int) (work_h)) = count)) (PreH8 : (((@Zlength Int) (work_i)) = count)) (PreH9 : (((@Zlength Int) (work_h1)) = count)) (PreH10 : (((@Zlength Int) (work_i1)) = count)) (PreH11 : (((@Zlength Int) (buffer_h)) = count)) (PreH12 : (((@Zlength Int) (buffer_i)) = count)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left <= k)) (PreH15 : (k <= right)) (PreH16 : (right <= count)) (PreH17 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle)) (PreH18 : (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right)) (PreH19 : (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right)) (PreH20 : (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k)) ,
  TT && emp 
|--
  EX buffer0_h_2 : (List Int), EX buffer0_i_2 : (List Int),
  “ (((@Zlength Int) (((@replace_Znth Int) (k) ((Znth k buffer_h (0 : Int))) (work_h1)))) = ((@Zlength Int) (work_mid_h))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (k) ((Znth k buffer_i (0 : Int))) (work_i1)))) = ((@Zlength Int) (work_mid_h))) ” &&
  “ (left <= (k + 1)) ” &&
  “ ((k + 1) <= right) ” &&
  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_h left middle) ” &&
  “ (HeightIndexRangeSortResultNLogN work_mid_h work_mid_h work_mid_h work_mid_h middle right) ” &&
  “ (HeightIndexRangeMergeResultNLogN work_mid_h work_mid_h buffer0_h_2 buffer0_i_2 buffer_h buffer_i left middle right) ” &&
  “ (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_mid_h work_mid_h ((@replace_Znth Int) (k) ((Znth k buffer_h (0 : Int))) (work_h1)) ((@replace_Znth Int) (k) ((Znth k buffer_i (0 : Int))) (work_i1)) left right (k + 1)) ”
  &&  emp
)

noncomputable def sortHeightIndexRangeNLogN_return_wit_1 : Prop :=
  (
forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((right - left) <= 1)) (PreH2 : (((@Zlength Int) (work0_h)) = count)) (PreH3 : (((@Zlength Int) (work0_i)) = count)) (PreH4 : (((@Zlength Int) (buffer0_h)) = count)) (PreH5 : (((@Zlength Int) (buffer0_i)) = count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right <= count)) (PreH9 : (count <= 100000)) ,
  (intArray.full workHeight count work0_h)
  ** (intArray.full workIndex count work0_i)
  ** (intArray.full bufferHeight count buffer0_h)
  ** (intArray.full bufferIndex count buffer0_i)
|--
  EX work_h : (List Int), EX work_i : (List Int), EX buffer_h : (List Int), EX buffer_i : (List Int),
  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left right) ”
  &&  (intArray.full workHeight count work_h)
  ** (intArray.full workIndex count work_i)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)
) ∨
(
forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (count : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((right - left) <= 1)) (PreH2 : (((@Zlength Int) (work0_h)) = count)) (PreH3 : (((@Zlength Int) (work0_i)) = count)) (PreH4 : (((@Zlength Int) (buffer0_h)) = count)) (PreH5 : (((@Zlength Int) (buffer0_i)) = count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right <= count)) (PreH9 : (count <= 100000)) ,
  TT && emp 
|--
  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work0_h work0_i left right) ”
  &&  emp
)

noncomputable def sortHeightIndexRangeNLogN_return_wit_1_split_goal_1 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (count : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((right - left) <= 1)) (PreH2 : (((@Zlength Int) (work0_h)) = count)) (PreH3 : (((@Zlength Int) (work0_i)) = count)) (PreH4 : (((@Zlength Int) (buffer0_h)) = count)) (PreH5 : (((@Zlength Int) (buffer0_i)) = count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right <= count)) (PreH9 : (count <= 100000)) ,
  (HeightIndexRangeSortResultNLogN work0_h work0_i work0_h work0_i left right)

noncomputable def sortHeightIndexRangeNLogN_return_wit_2 : Prop :=
  (
forall (work0_h : (List Int)) (work0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_mid_h : (List Int)) (work_mid_i : (List Int)) (work_h : (List Int)) (work_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (work_h1 : (List Int)) (work_i1 : (List Int)) (middle : Int) (k : Int) ,
forall (PreH1 : (k >= right)) (PreH2 : (count <= 100000)) (PreH3 : (left < middle)) (PreH4 : (middle < right)) (PreH5 : (((@Zlength Int) (work_mid_h)) = count)) (PreH6 : (((@Zlength Int) (work_mid_i)) = count)) (PreH7 : (((@Zlength Int) (work_h)) = count)) (PreH8 : (((@Zlength Int) (work_i)) = count)) (PreH9 : (((@Zlength Int) (work_h1)) = count)) (PreH10 : (((@Zlength Int) (work_i1)) = count)) (PreH11 : (((@Zlength Int) (buffer_h)) = count)) (PreH12 : (((@Zlength Int) (buffer_i)) = count)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left <= k)) (PreH15 : (k <= right)) (PreH16 : (right <= count)) (PreH17 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle)) (PreH18 : (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right)) (PreH19 : (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right)) (PreH20 : (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k)) ,
  (intArray.full workHeight count work_h1)
  ** (intArray.full workIndex count work_i1)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)
|--
  EX work_h_2 : (List Int), EX work_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_h_2 work_i_2 left right) ”
  &&  (intArray.full workHeight count work_h_2)
  ** (intArray.full workIndex count work_i_2)
  ** (intArray.full bufferHeight count buffer_h_2)
  ** (intArray.full bufferIndex count buffer_i_2)
) ∨
(
forall (work0_h : (List Int)) (work0_i : (List Int)) (count : Int) (left : Int) (right : Int) (work_mid_h : (List Int)) (work_mid_i : (List Int)) (work_h : (List Int)) (work_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (work_h1 : (List Int)) (work_i1 : (List Int)) (middle : Int) (k : Int) ,
forall (PreH1 : (k >= right)) (PreH2 : (count <= 100000)) (PreH3 : (left < middle)) (PreH4 : (middle < right)) (PreH5 : (((@Zlength Int) (work_mid_h)) = count)) (PreH6 : (((@Zlength Int) (work_mid_i)) = count)) (PreH7 : (((@Zlength Int) (work_h)) = count)) (PreH8 : (((@Zlength Int) (work_i)) = count)) (PreH9 : (((@Zlength Int) (work_h1)) = count)) (PreH10 : (((@Zlength Int) (work_i1)) = count)) (PreH11 : (((@Zlength Int) (buffer_h)) = count)) (PreH12 : (((@Zlength Int) (buffer_i)) = count)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left <= k)) (PreH15 : (k <= right)) (PreH16 : (right <= count)) (PreH17 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle)) (PreH18 : (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right)) (PreH19 : (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right)) (PreH20 : (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k)) ,
  TT && emp 
|--
  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_h1 work_i1 left right) ”
  &&  emp
)

noncomputable def sortHeightIndexRangeNLogN_return_wit_2_split_goal_1 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (count : Int) (left : Int) (right : Int) (work_mid_h : (List Int)) (work_mid_i : (List Int)) (work_h : (List Int)) (work_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (work_h1 : (List Int)) (work_i1 : (List Int)) (middle : Int) (k : Int) ,
forall (PreH1 : (k >= right)) (PreH2 : (count <= 100000)) (PreH3 : (left < middle)) (PreH4 : (middle < right)) (PreH5 : (((@Zlength Int) (work_mid_h)) = count)) (PreH6 : (((@Zlength Int) (work_mid_i)) = count)) (PreH7 : (((@Zlength Int) (work_h)) = count)) (PreH8 : (((@Zlength Int) (work_i)) = count)) (PreH9 : (((@Zlength Int) (work_h1)) = count)) (PreH10 : (((@Zlength Int) (work_i1)) = count)) (PreH11 : (((@Zlength Int) (buffer_h)) = count)) (PreH12 : (((@Zlength Int) (buffer_i)) = count)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left <= k)) (PreH15 : (k <= right)) (PreH16 : (right <= count)) (PreH17 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle)) (PreH18 : (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right)) (PreH19 : (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right)) (PreH20 : (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k)) ,
  (HeightIndexRangeSortResultNLogN work0_h work0_i work_h1 work_i1 left right)

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_1_pure : Prop :=
  (
forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((right - left) > 1)) (PreH2 : (((@Zlength Int) (work0_h)) = count)) (PreH3 : (((@Zlength Int) (work0_i)) = count)) (PreH4 : (((@Zlength Int) (buffer0_h)) = count)) (PreH5 : (((@Zlength Int) (buffer0_i)) = count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right <= count)) (PreH9 : (count <= 100000)) ,
  ((( &( "middle" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full workHeight count work0_h)
  ** (intArray.full workIndex count work0_i)
  ** (intArray.full bufferHeight count buffer0_h)
  ** (intArray.full bufferIndex count buffer0_i)
|--
  “ ((left + (Z.quot (right - left) 2)) <= count) ” &&
  “ (left <= (left + (Z.quot (right - left) 2))) ”
) ∨
(
forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) ,
forall (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + (Z.quot (right - left) 2)) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + (Z.quot (right - left) 2)) >= INT_MIN)) (PreH9 : ((right - left) > 1)) (PreH10 : (((@Zlength Int) (work0_h)) = count)) (PreH11 : (((@Zlength Int) (work0_i)) = count)) (PreH12 : (((@Zlength Int) (buffer0_h)) = count)) (PreH13 : (((@Zlength Int) (buffer0_i)) = count)) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left <= right)) (PreH16 : (right <= count)) (PreH17 : (count <= 100000)) ,
  ((( &( "middle" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full workHeight count work0_h)
  ** (intArray.full workIndex count work0_i)
  ** (intArray.full bufferHeight count buffer0_h)
  ** (intArray.full bufferIndex count buffer0_i)
|--
  “ (left <= (left + (Z.quot (right - left) 2))) ” &&
  “ ((left + (Z.quot (right - left) 2)) <= count) ”
)

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_1_pure_split_goal_1 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) ,
forall (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + (Z.quot (right - left) 2)) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + (Z.quot (right - left) 2)) >= INT_MIN)) (PreH9 : ((right - left) > 1)) (PreH10 : (((@Zlength Int) (work0_h)) = count)) (PreH11 : (((@Zlength Int) (work0_i)) = count)) (PreH12 : (((@Zlength Int) (buffer0_h)) = count)) (PreH13 : (((@Zlength Int) (buffer0_i)) = count)) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left <= right)) (PreH16 : (right <= count)) (PreH17 : (count <= 100000)) ,
  ((( &( "middle" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full workHeight count work0_h)
  ** (intArray.full workIndex count work0_i)
  ** (intArray.full bufferHeight count buffer0_h)
  ** (intArray.full bufferIndex count buffer0_i)
|--
  “ (left <= (left + (Z.quot (right - left) 2))) ”

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_1_pure_split_goal_2 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) ,
forall (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + (Z.quot (right - left) 2)) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + (Z.quot (right - left) 2)) >= INT_MIN)) (PreH9 : ((right - left) > 1)) (PreH10 : (((@Zlength Int) (work0_h)) = count)) (PreH11 : (((@Zlength Int) (work0_i)) = count)) (PreH12 : (((@Zlength Int) (buffer0_h)) = count)) (PreH13 : (((@Zlength Int) (buffer0_i)) = count)) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left <= right)) (PreH16 : (right <= count)) (PreH17 : (count <= 100000)) ,
  ((( &( "middle" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full workHeight count work0_h)
  ** (intArray.full workIndex count work0_i)
  ** (intArray.full bufferHeight count buffer0_h)
  ** (intArray.full bufferIndex count buffer0_i)
|--
  “ ((left + (Z.quot (right - left) 2)) <= count) ”

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_1_aux : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((right - left) > 1)) (PreH2 : (((@Zlength Int) (work0_h)) = count)) (PreH3 : (((@Zlength Int) (work0_i)) = count)) (PreH4 : (((@Zlength Int) (buffer0_h)) = count)) (PreH5 : (((@Zlength Int) (buffer0_i)) = count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right <= count)) (PreH9 : (count <= 100000)) ,
  (intArray.full workHeight count work0_h)
  ** (intArray.full workIndex count work0_i)
  ** (intArray.full bufferHeight count buffer0_h)
  ** (intArray.full bufferIndex count buffer0_i)
|--
  “ (((@Zlength Int) (work0_h)) = count) ” &&
  “ (((@Zlength Int) (work0_i)) = count) ” &&
  “ (((@Zlength Int) (buffer0_h)) = count) ” &&
  “ (((@Zlength Int) (buffer0_i)) = count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= (left + (Z.quot (right - left) 2))) ” &&
  “ ((left + (Z.quot (right - left) 2)) <= count) ” &&
  “ (count <= 100000) ” &&
  “ ((right - left) > 1) ” &&
  “ (((@Zlength Int) (work0_h)) = count) ” &&
  “ (((@Zlength Int) (work0_i)) = count) ” &&
  “ (((@Zlength Int) (buffer0_h)) = count) ” &&
  “ (((@Zlength Int) (buffer0_i)) = count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right <= count) ” &&
  “ (count <= 100000) ”
  &&  (intArray.full workHeight count work0_h)
  ** (intArray.full workIndex count work0_i)
  ** (intArray.full bufferHeight count buffer0_h)
  ** (intArray.full bufferIndex count buffer0_i)

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_1 : Prop := sortHeightIndexRangeNLogN_partial_solve_wit_1_pure -> sortHeightIndexRangeNLogN_partial_solve_wit_1_aux

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_2_pure : Prop :=
  (
forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + (Z.quot (right - left) 2)))) (PreH2 : ((right - left) > 1)) (PreH3 : (((@Zlength Int) (work0_h)) = count)) (PreH4 : (((@Zlength Int) (work0_i)) = count)) (PreH5 : (((@Zlength Int) (buffer0_h)) = count)) (PreH6 : (((@Zlength Int) (buffer0_i)) = count)) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right <= count)) (PreH10 : (count <= 100000)) ,
  (intArray.full workHeight count work_h)
  ** (intArray.full workIndex count work_i)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)
  ** ((( &( "middle" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((left + (Z.quot (right - left) 2)) <= right) ” &&
  “ ((0 : Int) <= (left + (Z.quot (right - left) 2))) ” &&
  “ (((@Zlength Int) (buffer_i)) = count) ” &&
  “ (((@Zlength Int) (buffer_h)) = count) ” &&
  “ (((@Zlength Int) (work_i)) = count) ” &&
  “ (((@Zlength Int) (work_h)) = count) ”
) ∨
(
forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + (Z.quot (right - left) 2)) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + (Z.quot (right - left) 2)) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + (Z.quot (right - left) 2)))) (PreH10 : ((right - left) > 1)) (PreH11 : (((@Zlength Int) (work0_h)) = count)) (PreH12 : (((@Zlength Int) (work0_i)) = count)) (PreH13 : (((@Zlength Int) (buffer0_h)) = count)) (PreH14 : (((@Zlength Int) (buffer0_i)) = count)) (PreH15 : ((0 : Int) <= left)) (PreH16 : (left <= right)) (PreH17 : (right <= count)) (PreH18 : (count <= 100000)) ,
  (intArray.full workHeight count work_h)
  ** (intArray.full workIndex count work_i)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)
  ** ((( &( "middle" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (((@Zlength Int) (work_h)) = count) ” &&
  “ (((@Zlength Int) (work_i)) = count) ” &&
  “ (((@Zlength Int) (buffer_h)) = count) ” &&
  “ (((@Zlength Int) (buffer_i)) = count) ” &&
  “ ((0 : Int) <= (left + (Z.quot (right - left) 2))) ” &&
  “ ((left + (Z.quot (right - left) 2)) <= right) ”
)

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_1 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + (Z.quot (right - left) 2)) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + (Z.quot (right - left) 2)) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + (Z.quot (right - left) 2)))) (PreH10 : ((right - left) > 1)) (PreH11 : (((@Zlength Int) (work0_h)) = count)) (PreH12 : (((@Zlength Int) (work0_i)) = count)) (PreH13 : (((@Zlength Int) (buffer0_h)) = count)) (PreH14 : (((@Zlength Int) (buffer0_i)) = count)) (PreH15 : ((0 : Int) <= left)) (PreH16 : (left <= right)) (PreH17 : (right <= count)) (PreH18 : (count <= 100000)) ,
  (intArray.full workHeight count work_h)
  ** (intArray.full workIndex count work_i)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)
  ** ((( &( "middle" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (((@Zlength Int) (work_h)) = count) ”

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_2 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + (Z.quot (right - left) 2)) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + (Z.quot (right - left) 2)) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + (Z.quot (right - left) 2)))) (PreH10 : ((right - left) > 1)) (PreH11 : (((@Zlength Int) (work0_h)) = count)) (PreH12 : (((@Zlength Int) (work0_i)) = count)) (PreH13 : (((@Zlength Int) (buffer0_h)) = count)) (PreH14 : (((@Zlength Int) (buffer0_i)) = count)) (PreH15 : ((0 : Int) <= left)) (PreH16 : (left <= right)) (PreH17 : (right <= count)) (PreH18 : (count <= 100000)) ,
  (intArray.full workHeight count work_h)
  ** (intArray.full workIndex count work_i)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)
  ** ((( &( "middle" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (((@Zlength Int) (work_i)) = count) ”

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_3 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + (Z.quot (right - left) 2)) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + (Z.quot (right - left) 2)) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + (Z.quot (right - left) 2)))) (PreH10 : ((right - left) > 1)) (PreH11 : (((@Zlength Int) (work0_h)) = count)) (PreH12 : (((@Zlength Int) (work0_i)) = count)) (PreH13 : (((@Zlength Int) (buffer0_h)) = count)) (PreH14 : (((@Zlength Int) (buffer0_i)) = count)) (PreH15 : ((0 : Int) <= left)) (PreH16 : (left <= right)) (PreH17 : (right <= count)) (PreH18 : (count <= 100000)) ,
  (intArray.full workHeight count work_h)
  ** (intArray.full workIndex count work_i)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)
  ** ((( &( "middle" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (((@Zlength Int) (buffer_h)) = count) ”

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_4 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + (Z.quot (right - left) 2)) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + (Z.quot (right - left) 2)) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + (Z.quot (right - left) 2)))) (PreH10 : ((right - left) > 1)) (PreH11 : (((@Zlength Int) (work0_h)) = count)) (PreH12 : (((@Zlength Int) (work0_i)) = count)) (PreH13 : (((@Zlength Int) (buffer0_h)) = count)) (PreH14 : (((@Zlength Int) (buffer0_i)) = count)) (PreH15 : ((0 : Int) <= left)) (PreH16 : (left <= right)) (PreH17 : (right <= count)) (PreH18 : (count <= 100000)) ,
  (intArray.full workHeight count work_h)
  ** (intArray.full workIndex count work_i)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)
  ** ((( &( "middle" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (((@Zlength Int) (buffer_i)) = count) ”

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_5 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + (Z.quot (right - left) 2)) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + (Z.quot (right - left) 2)) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + (Z.quot (right - left) 2)))) (PreH10 : ((right - left) > 1)) (PreH11 : (((@Zlength Int) (work0_h)) = count)) (PreH12 : (((@Zlength Int) (work0_i)) = count)) (PreH13 : (((@Zlength Int) (buffer0_h)) = count)) (PreH14 : (((@Zlength Int) (buffer0_i)) = count)) (PreH15 : ((0 : Int) <= left)) (PreH16 : (left <= right)) (PreH17 : (right <= count)) (PreH18 : (count <= 100000)) ,
  (intArray.full workHeight count work_h)
  ** (intArray.full workIndex count work_i)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)
  ** ((( &( "middle" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((0 : Int) <= (left + (Z.quot (right - left) 2))) ”

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_2_pure_split_goal_6 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + (Z.quot (right - left) 2)) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + (Z.quot (right - left) 2)) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + (Z.quot (right - left) 2)))) (PreH10 : ((right - left) > 1)) (PreH11 : (((@Zlength Int) (work0_h)) = count)) (PreH12 : (((@Zlength Int) (work0_i)) = count)) (PreH13 : (((@Zlength Int) (buffer0_h)) = count)) (PreH14 : (((@Zlength Int) (buffer0_i)) = count)) (PreH15 : ((0 : Int) <= left)) (PreH16 : (left <= right)) (PreH17 : (right <= count)) (PreH18 : (count <= 100000)) ,
  (intArray.full workHeight count work_h)
  ** (intArray.full workIndex count work_i)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)
  ** ((( &( "middle" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((left + (Z.quot (right - left) 2)) <= right) ”

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_2_aux : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + (Z.quot (right - left) 2)))) (PreH2 : ((right - left) > 1)) (PreH3 : (((@Zlength Int) (work0_h)) = count)) (PreH4 : (((@Zlength Int) (work0_i)) = count)) (PreH5 : (((@Zlength Int) (buffer0_h)) = count)) (PreH6 : (((@Zlength Int) (buffer0_i)) = count)) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right <= count)) (PreH10 : (count <= 100000)) ,
  (intArray.full workHeight count work_h)
  ** (intArray.full workIndex count work_i)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)
|--
  “ (((@Zlength Int) (work_h)) = count) ” &&
  “ (((@Zlength Int) (work_i)) = count) ” &&
  “ (((@Zlength Int) (buffer_h)) = count) ” &&
  “ (((@Zlength Int) (buffer_i)) = count) ” &&
  “ ((0 : Int) <= (left + (Z.quot (right - left) 2))) ” &&
  “ ((left + (Z.quot (right - left) 2)) <= right) ” &&
  “ (right <= count) ” &&
  “ (count <= 100000) ” &&
  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + (Z.quot (right - left) 2))) ” &&
  “ ((right - left) > 1) ” &&
  “ (((@Zlength Int) (work0_h)) = count) ” &&
  “ (((@Zlength Int) (work0_i)) = count) ” &&
  “ (((@Zlength Int) (buffer0_h)) = count) ” &&
  “ (((@Zlength Int) (buffer0_i)) = count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right <= count) ” &&
  “ (count <= 100000) ”
  &&  (intArray.full workHeight count work_h)
  ** (intArray.full workIndex count work_i)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_2 : Prop := sortHeightIndexRangeNLogN_partial_solve_wit_2_pure -> sortHeightIndexRangeNLogN_partial_solve_wit_2_aux

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_3_pure : Prop :=
  (
forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_h : (List Int)) (work_i : (List Int)) (work_h_2 : (List Int)) (work_i_2 : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + (Z.quot (right - left) 2)) right)) (PreH2 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + (Z.quot (right - left) 2)))) (PreH3 : ((right - left) > 1)) (PreH4 : (((@Zlength Int) (work0_h)) = count)) (PreH5 : (((@Zlength Int) (work0_i)) = count)) (PreH6 : (((@Zlength Int) (buffer0_h)) = count)) (PreH7 : (((@Zlength Int) (buffer0_i)) = count)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= right)) (PreH10 : (right <= count)) (PreH11 : (count <= 100000)) ,
  (intArray.full workHeight count work_h_2)
  ** (intArray.full workIndex count work_i_2)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)
  ** ((( &( "middle" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (HeightIndexRangeDescendingNLogN work_h_2 (left + (Z.quot (right - left) 2)) right) ” &&
  “ (HeightIndexRangeDescendingNLogN work_h_2 left (left + (Z.quot (right - left) 2))) ” &&
  “ ((left + (Z.quot (right - left) 2)) <= right) ” &&
  “ (left <= (left + (Z.quot (right - left) 2))) ” &&
  “ (((@Zlength Int) (buffer_i)) = count) ” &&
  “ (((@Zlength Int) (buffer_h)) = count) ” &&
  “ (((@Zlength Int) (work_i_2)) = count) ” &&
  “ (((@Zlength Int) (work_h_2)) = count) ”
) ∨
(
forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_h : (List Int)) (work_i : (List Int)) (work_h_2 : (List Int)) (work_i_2 : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + (Z.quot (right - left) 2)) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + (Z.quot (right - left) 2)) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + (Z.quot (right - left) 2)) right)) (PreH10 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + (Z.quot (right - left) 2)))) (PreH11 : ((right - left) > 1)) (PreH12 : (((@Zlength Int) (work0_h)) = count)) (PreH13 : (((@Zlength Int) (work0_i)) = count)) (PreH14 : (((@Zlength Int) (buffer0_h)) = count)) (PreH15 : (((@Zlength Int) (buffer0_i)) = count)) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left <= right)) (PreH18 : (right <= count)) (PreH19 : (count <= 100000)) ,
  (intArray.full workHeight count work_h_2)
  ** (intArray.full workIndex count work_i_2)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)
  ** ((( &( "middle" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (((@Zlength Int) (work_h_2)) = count) ” &&
  “ (((@Zlength Int) (work_i_2)) = count) ” &&
  “ (((@Zlength Int) (buffer_h)) = count) ” &&
  “ (((@Zlength Int) (buffer_i)) = count) ” &&
  “ (left <= (left + (Z.quot (right - left) 2))) ” &&
  “ ((left + (Z.quot (right - left) 2)) <= right) ” &&
  “ (HeightIndexRangeDescendingNLogN work_h_2 left (left + (Z.quot (right - left) 2))) ” &&
  “ (HeightIndexRangeDescendingNLogN work_h_2 (left + (Z.quot (right - left) 2)) right) ”
)

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_1 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_h : (List Int)) (work_i : (List Int)) (work_h_2 : (List Int)) (work_i_2 : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + (Z.quot (right - left) 2)) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + (Z.quot (right - left) 2)) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + (Z.quot (right - left) 2)) right)) (PreH10 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + (Z.quot (right - left) 2)))) (PreH11 : ((right - left) > 1)) (PreH12 : (((@Zlength Int) (work0_h)) = count)) (PreH13 : (((@Zlength Int) (work0_i)) = count)) (PreH14 : (((@Zlength Int) (buffer0_h)) = count)) (PreH15 : (((@Zlength Int) (buffer0_i)) = count)) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left <= right)) (PreH18 : (right <= count)) (PreH19 : (count <= 100000)) ,
  (intArray.full workHeight count work_h_2)
  ** (intArray.full workIndex count work_i_2)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)
  ** ((( &( "middle" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (((@Zlength Int) (work_h_2)) = count) ”

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_2 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_h : (List Int)) (work_i : (List Int)) (work_h_2 : (List Int)) (work_i_2 : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + (Z.quot (right - left) 2)) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + (Z.quot (right - left) 2)) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + (Z.quot (right - left) 2)) right)) (PreH10 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + (Z.quot (right - left) 2)))) (PreH11 : ((right - left) > 1)) (PreH12 : (((@Zlength Int) (work0_h)) = count)) (PreH13 : (((@Zlength Int) (work0_i)) = count)) (PreH14 : (((@Zlength Int) (buffer0_h)) = count)) (PreH15 : (((@Zlength Int) (buffer0_i)) = count)) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left <= right)) (PreH18 : (right <= count)) (PreH19 : (count <= 100000)) ,
  (intArray.full workHeight count work_h_2)
  ** (intArray.full workIndex count work_i_2)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)
  ** ((( &( "middle" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (((@Zlength Int) (work_i_2)) = count) ”

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_3 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_h : (List Int)) (work_i : (List Int)) (work_h_2 : (List Int)) (work_i_2 : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + (Z.quot (right - left) 2)) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + (Z.quot (right - left) 2)) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + (Z.quot (right - left) 2)) right)) (PreH10 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + (Z.quot (right - left) 2)))) (PreH11 : ((right - left) > 1)) (PreH12 : (((@Zlength Int) (work0_h)) = count)) (PreH13 : (((@Zlength Int) (work0_i)) = count)) (PreH14 : (((@Zlength Int) (buffer0_h)) = count)) (PreH15 : (((@Zlength Int) (buffer0_i)) = count)) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left <= right)) (PreH18 : (right <= count)) (PreH19 : (count <= 100000)) ,
  (intArray.full workHeight count work_h_2)
  ** (intArray.full workIndex count work_i_2)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)
  ** ((( &( "middle" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (((@Zlength Int) (buffer_h)) = count) ”

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_4 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_h : (List Int)) (work_i : (List Int)) (work_h_2 : (List Int)) (work_i_2 : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + (Z.quot (right - left) 2)) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + (Z.quot (right - left) 2)) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + (Z.quot (right - left) 2)) right)) (PreH10 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + (Z.quot (right - left) 2)))) (PreH11 : ((right - left) > 1)) (PreH12 : (((@Zlength Int) (work0_h)) = count)) (PreH13 : (((@Zlength Int) (work0_i)) = count)) (PreH14 : (((@Zlength Int) (buffer0_h)) = count)) (PreH15 : (((@Zlength Int) (buffer0_i)) = count)) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left <= right)) (PreH18 : (right <= count)) (PreH19 : (count <= 100000)) ,
  (intArray.full workHeight count work_h_2)
  ** (intArray.full workIndex count work_i_2)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)
  ** ((( &( "middle" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (((@Zlength Int) (buffer_i)) = count) ”

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_5 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_h : (List Int)) (work_i : (List Int)) (work_h_2 : (List Int)) (work_i_2 : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + (Z.quot (right - left) 2)) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + (Z.quot (right - left) 2)) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + (Z.quot (right - left) 2)) right)) (PreH10 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + (Z.quot (right - left) 2)))) (PreH11 : ((right - left) > 1)) (PreH12 : (((@Zlength Int) (work0_h)) = count)) (PreH13 : (((@Zlength Int) (work0_i)) = count)) (PreH14 : (((@Zlength Int) (buffer0_h)) = count)) (PreH15 : (((@Zlength Int) (buffer0_i)) = count)) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left <= right)) (PreH18 : (right <= count)) (PreH19 : (count <= 100000)) ,
  (intArray.full workHeight count work_h_2)
  ** (intArray.full workIndex count work_i_2)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)
  ** ((( &( "middle" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (left <= (left + (Z.quot (right - left) 2))) ”

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_6 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_h : (List Int)) (work_i : (List Int)) (work_h_2 : (List Int)) (work_i_2 : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + (Z.quot (right - left) 2)) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + (Z.quot (right - left) 2)) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + (Z.quot (right - left) 2)) right)) (PreH10 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + (Z.quot (right - left) 2)))) (PreH11 : ((right - left) > 1)) (PreH12 : (((@Zlength Int) (work0_h)) = count)) (PreH13 : (((@Zlength Int) (work0_i)) = count)) (PreH14 : (((@Zlength Int) (buffer0_h)) = count)) (PreH15 : (((@Zlength Int) (buffer0_i)) = count)) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left <= right)) (PreH18 : (right <= count)) (PreH19 : (count <= 100000)) ,
  (intArray.full workHeight count work_h_2)
  ** (intArray.full workIndex count work_i_2)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)
  ** ((( &( "middle" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((left + (Z.quot (right - left) 2)) <= right) ”

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_7 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_h : (List Int)) (work_i : (List Int)) (work_h_2 : (List Int)) (work_i_2 : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + (Z.quot (right - left) 2)) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + (Z.quot (right - left) 2)) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + (Z.quot (right - left) 2)) right)) (PreH10 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + (Z.quot (right - left) 2)))) (PreH11 : ((right - left) > 1)) (PreH12 : (((@Zlength Int) (work0_h)) = count)) (PreH13 : (((@Zlength Int) (work0_i)) = count)) (PreH14 : (((@Zlength Int) (buffer0_h)) = count)) (PreH15 : (((@Zlength Int) (buffer0_i)) = count)) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left <= right)) (PreH18 : (right <= count)) (PreH19 : (count <= 100000)) ,
  (intArray.full workHeight count work_h_2)
  ** (intArray.full workIndex count work_i_2)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)
  ** ((( &( "middle" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (HeightIndexRangeDescendingNLogN work_h_2 left (left + (Z.quot (right - left) 2))) ”

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_3_pure_split_goal_8 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_h : (List Int)) (work_i : (List Int)) (work_h_2 : (List Int)) (work_i_2 : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((left + (Z.quot (right - left) 2)) <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((left + (Z.quot (right - left) 2)) >= INT_MIN)) (PreH9 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + (Z.quot (right - left) 2)) right)) (PreH10 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + (Z.quot (right - left) 2)))) (PreH11 : ((right - left) > 1)) (PreH12 : (((@Zlength Int) (work0_h)) = count)) (PreH13 : (((@Zlength Int) (work0_i)) = count)) (PreH14 : (((@Zlength Int) (buffer0_h)) = count)) (PreH15 : (((@Zlength Int) (buffer0_i)) = count)) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left <= right)) (PreH18 : (right <= count)) (PreH19 : (count <= 100000)) ,
  (intArray.full workHeight count work_h_2)
  ** (intArray.full workIndex count work_i_2)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)
  ** ((( &( "middle" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "workHeight" ) )) # Ptr |-> (workHeight))
  ** ((( &( "workIndex" ) )) # Ptr |-> (workIndex))
  ** ((( &( "bufferHeight" ) )) # Ptr |-> (bufferHeight))
  ** ((( &( "bufferIndex" ) )) # Ptr |-> (bufferIndex))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (HeightIndexRangeDescendingNLogN work_h_2 (left + (Z.quot (right - left) 2)) right) ”

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_3_aux : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_h : (List Int)) (work_i : (List Int)) (work_h_2 : (List Int)) (work_i_2 : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + (Z.quot (right - left) 2)) right)) (PreH2 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + (Z.quot (right - left) 2)))) (PreH3 : ((right - left) > 1)) (PreH4 : (((@Zlength Int) (work0_h)) = count)) (PreH5 : (((@Zlength Int) (work0_i)) = count)) (PreH6 : (((@Zlength Int) (buffer0_h)) = count)) (PreH7 : (((@Zlength Int) (buffer0_i)) = count)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= right)) (PreH10 : (right <= count)) (PreH11 : (count <= 100000)) ,
  (intArray.full workHeight count work_h_2)
  ** (intArray.full workIndex count work_i_2)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)
|--
  “ (((@Zlength Int) (work_h_2)) = count) ” &&
  “ (((@Zlength Int) (work_i_2)) = count) ” &&
  “ (((@Zlength Int) (buffer_h)) = count) ” &&
  “ (((@Zlength Int) (buffer_i)) = count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= (left + (Z.quot (right - left) 2))) ” &&
  “ ((left + (Z.quot (right - left) 2)) <= right) ” &&
  “ (right <= count) ” &&
  “ (HeightIndexRangeDescendingNLogN work_h_2 left (left + (Z.quot (right - left) 2))) ” &&
  “ (HeightIndexRangeDescendingNLogN work_h_2 (left + (Z.quot (right - left) 2)) right) ” &&
  “ (HeightIndexRangeSortResultNLogN work_h work_i work_h_2 work_i_2 (left + (Z.quot (right - left) 2)) right) ” &&
  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left (left + (Z.quot (right - left) 2))) ” &&
  “ ((right - left) > 1) ” &&
  “ (((@Zlength Int) (work0_h)) = count) ” &&
  “ (((@Zlength Int) (work0_i)) = count) ” &&
  “ (((@Zlength Int) (buffer0_h)) = count) ” &&
  “ (((@Zlength Int) (buffer0_i)) = count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right <= count) ” &&
  “ (count <= 100000) ”
  &&  (intArray.full workHeight count work_h_2)
  ** (intArray.full workIndex count work_i_2)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_3 : Prop := sortHeightIndexRangeNLogN_partial_solve_wit_3_pure -> sortHeightIndexRangeNLogN_partial_solve_wit_3_aux

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_4 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_mid_h : (List Int)) (work_mid_i : (List Int)) (work_h : (List Int)) (work_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (work_h1 : (List Int)) (work_i1 : (List Int)) (middle : Int) (k : Int) ,
forall (PreH1 : (k < right)) (PreH2 : (count <= 100000)) (PreH3 : (left < middle)) (PreH4 : (middle < right)) (PreH5 : (((@Zlength Int) (work_mid_h)) = count)) (PreH6 : (((@Zlength Int) (work_mid_i)) = count)) (PreH7 : (((@Zlength Int) (work_h)) = count)) (PreH8 : (((@Zlength Int) (work_i)) = count)) (PreH9 : (((@Zlength Int) (work_h1)) = count)) (PreH10 : (((@Zlength Int) (work_i1)) = count)) (PreH11 : (((@Zlength Int) (buffer_h)) = count)) (PreH12 : (((@Zlength Int) (buffer_i)) = count)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left <= k)) (PreH15 : (k <= right)) (PreH16 : (right <= count)) (PreH17 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle)) (PreH18 : (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right)) (PreH19 : (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right)) (PreH20 : (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k)) ,
  (intArray.full workHeight count work_h1)
  ** (intArray.full workIndex count work_i1)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i)
|--
  “ (k < right) ” &&
  “ (count <= 100000) ” &&
  “ (left < middle) ” &&
  “ (middle < right) ” &&
  “ (((@Zlength Int) (work_mid_h)) = count) ” &&
  “ (((@Zlength Int) (work_mid_i)) = count) ” &&
  “ (((@Zlength Int) (work_h)) = count) ” &&
  “ (((@Zlength Int) (work_i)) = count) ” &&
  “ (((@Zlength Int) (work_h1)) = count) ” &&
  “ (((@Zlength Int) (work_i1)) = count) ” &&
  “ (((@Zlength Int) (buffer_h)) = count) ” &&
  “ (((@Zlength Int) (buffer_i)) = count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= k) ” &&
  “ (k <= right) ” &&
  “ (right <= count) ” &&
  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle) ” &&
  “ (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right) ” &&
  “ (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right) ” &&
  “ (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k) ”
  &&  (((bufferHeight + (k * sizeof(INT)))) # Int |-> ((Znth k buffer_h (0 : Int))))
  ** (intArray.missing_i bufferHeight k (0 : Int) count buffer_h)
  ** (intArray.full workHeight count work_h1)
  ** (intArray.full workIndex count work_i1)
  ** (intArray.full bufferIndex count buffer_i)

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_5 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_mid_h : (List Int)) (work_mid_i : (List Int)) (work_h : (List Int)) (work_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (work_h1 : (List Int)) (work_i1 : (List Int)) (middle : Int) (k : Int) ,
forall (PreH1 : (k < right)) (PreH2 : (count <= 100000)) (PreH3 : (left < middle)) (PreH4 : (middle < right)) (PreH5 : (((@Zlength Int) (work_mid_h)) = count)) (PreH6 : (((@Zlength Int) (work_mid_i)) = count)) (PreH7 : (((@Zlength Int) (work_h)) = count)) (PreH8 : (((@Zlength Int) (work_i)) = count)) (PreH9 : (((@Zlength Int) (work_h1)) = count)) (PreH10 : (((@Zlength Int) (work_i1)) = count)) (PreH11 : (((@Zlength Int) (buffer_h)) = count)) (PreH12 : (((@Zlength Int) (buffer_i)) = count)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left <= k)) (PreH15 : (k <= right)) (PreH16 : (right <= count)) (PreH17 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle)) (PreH18 : (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right)) (PreH19 : (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right)) (PreH20 : (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k)) ,
  (intArray.full bufferHeight count buffer_h)
  ** (intArray.full workHeight count work_h1)
  ** (intArray.full workIndex count work_i1)
  ** (intArray.full bufferIndex count buffer_i)
|--
  “ (k < right) ” &&
  “ (count <= 100000) ” &&
  “ (left < middle) ” &&
  “ (middle < right) ” &&
  “ (((@Zlength Int) (work_mid_h)) = count) ” &&
  “ (((@Zlength Int) (work_mid_i)) = count) ” &&
  “ (((@Zlength Int) (work_h)) = count) ” &&
  “ (((@Zlength Int) (work_i)) = count) ” &&
  “ (((@Zlength Int) (work_h1)) = count) ” &&
  “ (((@Zlength Int) (work_i1)) = count) ” &&
  “ (((@Zlength Int) (buffer_h)) = count) ” &&
  “ (((@Zlength Int) (buffer_i)) = count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= k) ” &&
  “ (k <= right) ” &&
  “ (right <= count) ” &&
  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle) ” &&
  “ (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right) ” &&
  “ (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right) ” &&
  “ (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k) ”
  &&  (((workHeight + (k * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i workHeight k (0 : Int) count work_h1)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full workIndex count work_i1)
  ** (intArray.full bufferIndex count buffer_i)

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_6 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_mid_h : (List Int)) (work_mid_i : (List Int)) (work_h : (List Int)) (work_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (work_h1 : (List Int)) (work_i1 : (List Int)) (middle : Int) (k : Int) ,
forall (PreH1 : (k < right)) (PreH2 : (count <= 100000)) (PreH3 : (left < middle)) (PreH4 : (middle < right)) (PreH5 : (((@Zlength Int) (work_mid_h)) = count)) (PreH6 : (((@Zlength Int) (work_mid_i)) = count)) (PreH7 : (((@Zlength Int) (work_h)) = count)) (PreH8 : (((@Zlength Int) (work_i)) = count)) (PreH9 : (((@Zlength Int) (work_h1)) = count)) (PreH10 : (((@Zlength Int) (work_i1)) = count)) (PreH11 : (((@Zlength Int) (buffer_h)) = count)) (PreH12 : (((@Zlength Int) (buffer_i)) = count)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left <= k)) (PreH15 : (k <= right)) (PreH16 : (right <= count)) (PreH17 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle)) (PreH18 : (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right)) (PreH19 : (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right)) (PreH20 : (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k)) ,
  (intArray.full workHeight count ((@replace_Znth Int) (k) ((Znth k buffer_h (0 : Int))) (work_h1)))
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full workIndex count work_i1)
  ** (intArray.full bufferIndex count buffer_i)
|--
  “ (k < right) ” &&
  “ (count <= 100000) ” &&
  “ (left < middle) ” &&
  “ (middle < right) ” &&
  “ (((@Zlength Int) (work_mid_h)) = count) ” &&
  “ (((@Zlength Int) (work_mid_i)) = count) ” &&
  “ (((@Zlength Int) (work_h)) = count) ” &&
  “ (((@Zlength Int) (work_i)) = count) ” &&
  “ (((@Zlength Int) (work_h1)) = count) ” &&
  “ (((@Zlength Int) (work_i1)) = count) ” &&
  “ (((@Zlength Int) (buffer_h)) = count) ” &&
  “ (((@Zlength Int) (buffer_i)) = count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= k) ” &&
  “ (k <= right) ” &&
  “ (right <= count) ” &&
  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle) ” &&
  “ (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right) ” &&
  “ (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right) ” &&
  “ (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k) ”
  &&  (((bufferIndex + (k * sizeof(INT)))) # Int |-> ((Znth k buffer_i (0 : Int))))
  ** (intArray.missing_i bufferIndex k (0 : Int) count buffer_i)
  ** (intArray.full workHeight count ((@replace_Znth Int) (k) ((Znth k buffer_h (0 : Int))) (work_h1)))
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full workIndex count work_i1)

noncomputable def sortHeightIndexRangeNLogN_partial_solve_wit_7 : Prop :=
  forall (work0_h : (List Int)) (work0_i : (List Int)) (workHeight : Int) (workIndex : Int) (bufferHeight : Int) (bufferIndex : Int) (count : Int) (left : Int) (right : Int) (work_mid_h : (List Int)) (work_mid_i : (List Int)) (work_h : (List Int)) (work_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (work_h1 : (List Int)) (work_i1 : (List Int)) (middle : Int) (k : Int) ,
forall (PreH1 : (k < right)) (PreH2 : (count <= 100000)) (PreH3 : (left < middle)) (PreH4 : (middle < right)) (PreH5 : (((@Zlength Int) (work_mid_h)) = count)) (PreH6 : (((@Zlength Int) (work_mid_i)) = count)) (PreH7 : (((@Zlength Int) (work_h)) = count)) (PreH8 : (((@Zlength Int) (work_i)) = count)) (PreH9 : (((@Zlength Int) (work_h1)) = count)) (PreH10 : (((@Zlength Int) (work_i1)) = count)) (PreH11 : (((@Zlength Int) (buffer_h)) = count)) (PreH12 : (((@Zlength Int) (buffer_i)) = count)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left <= k)) (PreH15 : (k <= right)) (PreH16 : (right <= count)) (PreH17 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle)) (PreH18 : (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right)) (PreH19 : (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right)) (PreH20 : (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k)) ,
  (intArray.full bufferIndex count buffer_i)
  ** (intArray.full workHeight count ((@replace_Znth Int) (k) ((Znth k buffer_h (0 : Int))) (work_h1)))
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full workIndex count work_i1)
|--
  “ (k < right) ” &&
  “ (count <= 100000) ” &&
  “ (left < middle) ” &&
  “ (middle < right) ” &&
  “ (((@Zlength Int) (work_mid_h)) = count) ” &&
  “ (((@Zlength Int) (work_mid_i)) = count) ” &&
  “ (((@Zlength Int) (work_h)) = count) ” &&
  “ (((@Zlength Int) (work_i)) = count) ” &&
  “ (((@Zlength Int) (work_h1)) = count) ” &&
  “ (((@Zlength Int) (work_i1)) = count) ” &&
  “ (((@Zlength Int) (buffer_h)) = count) ” &&
  “ (((@Zlength Int) (buffer_i)) = count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= k) ” &&
  “ (k <= right) ” &&
  “ (right <= count) ” &&
  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_mid_h work_mid_i left middle) ” &&
  “ (HeightIndexRangeSortResultNLogN work_mid_h work_mid_i work_h work_i middle right) ” &&
  “ (HeightIndexRangeMergeResultNLogN work_h work_i buffer0_h buffer0_i buffer_h buffer_i left middle right) ” &&
  “ (CopyHeightIndexPrefixNLogN buffer_h buffer_i work_h work_i work_h1 work_i1 left right k) ”
  &&  (((workIndex + (k * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i workIndex k (0 : Int) count work_i1)
  ** (intArray.full bufferIndex count buffer_i)
  ** (intArray.full workHeight count ((@replace_Znth Int) (k) ((Znth k buffer_h (0 : Int))) (work_h1)))
  ** (intArray.full bufferHeight count buffer_h)

noncomputable def maxAreaNLogN_safety_wit_1 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "k" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "bufferIndex" ) ) 100000)
  ** (intArray.undef_full ( &( "bufferHeight" ) ) 100000)
  ** (intArray.undef_full ( &( "workIndex" ) ) 100000)
  ** (intArray.undef_full ( &( "workHeight" ) ) 100000)
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** (intArray.full height heightSize l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def maxAreaNLogN_safety_wit_2 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Int) (work_h)) = k)) (PreH8 : (((@Zlength Int) (work_i)) = k)) (PreH9 : (((@Zlength Int) (buffer_h)) = k)) (PreH10 : (((@Zlength Int) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k)) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full ( &( "bufferIndex" ) ) (k + 1) (buffer_i ++ (k :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) (k + 1) heightSize)
  ** (intArray.full ( &( "bufferHeight" ) ) (k + 1) (buffer_h ++ ((Znth k l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) (k + 1) heightSize)
  ** (intArray.full ( &( "workIndex" ) ) (k + 1) (work_i ++ (k :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "workIndex" ) ) (k + 1) heightSize)
  ** (intArray.full ( &( "workHeight" ) ) (k + 1) (work_h ++ ((Znth k l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "workHeight" ) ) (k + 1) heightSize)
  ** (intArray.full height heightSize l)
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_safety_wit_3 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (((@Zlength Int) (work0_h)) = heightSize)) (PreH5 : (((@Zlength Int) (work0_i)) = heightSize)) (PreH6 : (((@Zlength Int) (buffer0_h)) = heightSize)) (PreH7 : (((@Zlength Int) (buffer0_i)) = heightSize)) (PreH8 : (WorkspacePrefixNLogN l work0_h work0_i heightSize)) (PreH9 : (WorkspacePrefixNLogN l buffer0_h buffer0_i heightSize)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** (intArray.full height heightSize l)
  ** (intArray.full (( &( "workHeight" ) ) + ((0 : Int) * sizeof(INT))) heightSize work0_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full (( &( "workIndex" ) ) + ((0 : Int) * sizeof(INT))) heightSize work0_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full (( &( "bufferHeight" ) ) + ((0 : Int) * sizeof(INT))) heightSize buffer0_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full (( &( "bufferIndex" ) ) + ((0 : Int) * sizeof(INT))) heightSize buffer0_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def maxAreaNLogN_safety_wit_4 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (((@Zlength Int) (work0_h)) = heightSize)) (PreH5 : (((@Zlength Int) (work0_i)) = heightSize)) (PreH6 : (((@Zlength Int) (buffer0_h)) = heightSize)) (PreH7 : (((@Zlength Int) (buffer0_i)) = heightSize)) (PreH8 : (WorkspacePrefixNLogN l work0_h work0_i heightSize)) (PreH9 : (WorkspacePrefixNLogN l buffer0_h buffer0_i heightSize)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** (intArray.full height heightSize l)
  ** (intArray.full (( &( "workHeight" ) ) + ((0 : Int) * sizeof(INT))) heightSize work0_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full (( &( "workIndex" ) ) + ((0 : Int) * sizeof(INT))) heightSize work0_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full (( &( "bufferHeight" ) ) + ((0 : Int) * sizeof(INT))) heightSize buffer0_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full (( &( "bufferIndex" ) ) + ((0 : Int) * sizeof(INT))) heightSize buffer0_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def maxAreaNLogN_safety_wit_5 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (((@Zlength Int) (work0_h)) = heightSize)) (PreH5 : (((@Zlength Int) (work0_i)) = heightSize)) (PreH6 : (((@Zlength Int) (buffer0_h)) = heightSize)) (PreH7 : (((@Zlength Int) (buffer0_i)) = heightSize)) (PreH8 : (WorkspacePrefixNLogN l work0_h work0_i heightSize)) (PreH9 : (WorkspacePrefixNLogN l buffer0_h buffer0_i heightSize)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** (intArray.full height heightSize l)
  ** (intArray.full (( &( "workHeight" ) ) + ((0 : Int) * sizeof(INT))) heightSize work0_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full (( &( "workIndex" ) ) + ((0 : Int) * sizeof(INT))) heightSize work0_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full (( &( "bufferHeight" ) ) + ((0 : Int) * sizeof(INT))) heightSize buffer0_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full (( &( "bufferIndex" ) ) + ((0 : Int) * sizeof(INT))) heightSize buffer0_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def maxAreaNLogN_safety_wit_6 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (((@Zlength Int) (work0_h)) = heightSize)) (PreH5 : (((@Zlength Int) (work0_i)) = heightSize)) (PreH6 : (((@Zlength Int) (buffer0_h)) = heightSize)) (PreH7 : (((@Zlength Int) (buffer0_i)) = heightSize)) (PreH8 : (WorkspacePrefixNLogN l work0_h work0_i heightSize)) (PreH9 : (WorkspacePrefixNLogN l buffer0_h buffer0_i heightSize)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** (intArray.full height heightSize l)
  ** (intArray.full (( &( "workHeight" ) ) + ((0 : Int) * sizeof(INT))) heightSize work0_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full (( &( "workIndex" ) ) + ((0 : Int) * sizeof(INT))) heightSize work0_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full (( &( "bufferHeight" ) ) + ((0 : Int) * sizeof(INT))) heightSize buffer0_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full (( &( "bufferIndex" ) ) + ((0 : Int) * sizeof(INT))) heightSize buffer0_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def maxAreaNLogN_safety_wit_7 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (((@Zlength Int) (work0_h)) = heightSize)) (PreH5 : (((@Zlength Int) (work0_i)) = heightSize)) (PreH6 : (((@Zlength Int) (buffer0_h)) = heightSize)) (PreH7 : (((@Zlength Int) (buffer0_i)) = heightSize)) (PreH8 : (WorkspacePrefixNLogN l work0_h work0_i heightSize)) (PreH9 : (WorkspacePrefixNLogN l buffer0_h buffer0_i heightSize)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** (intArray.full height heightSize l)
  ** (intArray.full (( &( "workHeight" ) ) + ((0 : Int) * sizeof(INT))) heightSize work0_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full (( &( "workIndex" ) ) + ((0 : Int) * sizeof(INT))) heightSize work0_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full (( &( "bufferHeight" ) ) + ((0 : Int) * sizeof(INT))) heightSize buffer0_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full (( &( "bufferIndex" ) ) + ((0 : Int) * sizeof(INT))) heightSize buffer0_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def maxAreaNLogN_safety_wit_8 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "minimumIndex" ) )) # Int |->_)
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def maxAreaNLogN_safety_wit_9 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "maximumIndex" ) )) # Int |->_)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** ((( &( "minimumIndex" ) )) # Int |-> ((Znth (0 : Int) sorted_i (0 : Int))))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def maxAreaNLogN_safety_wit_10 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "maximumArea" ) )) # Int |->_)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** ((( &( "maximumIndex" ) )) # Int |-> ((Znth (0 : Int) sorted_i (0 : Int))))
  ** ((( &( "minimumIndex" ) )) # Int |-> ((Znth (0 : Int) sorted_i (0 : Int))))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def maxAreaNLogN_safety_wit_11 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "k" ) )) # Int |->_)
  ** ((( &( "maximumArea" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** ((( &( "maximumIndex" ) )) # Int |-> ((Znth (0 : Int) sorted_i (0 : Int))))
  ** ((( &( "minimumIndex" ) )) # Int |-> ((Znth (0 : Int) sorted_i (0 : Int))))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def maxAreaNLogN_safety_wit_12 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : ((0 : Int) <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : ((0 : Int) <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "distanceToMinimum" ) )) # Int |->_)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** ((( &( "currentHeight" ) )) # Int |-> ((Znth k sorted_h (0 : Int))))
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** ((( &( "index" ) )) # Int |-> ((Znth k sorted_i (0 : Int))))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ”
) ∨
(
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : ((0 : Int) <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : ((0 : Int) <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "distanceToMinimum" ) )) # Int |->_)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** ((( &( "currentHeight" ) )) # Int |-> ((Znth k sorted_h (0 : Int))))
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** ((( &( "index" ) )) # Int |-> ((Znth k sorted_i (0 : Int))))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ”
)

noncomputable def maxAreaNLogN_safety_wit_12_split_goal_1 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : ((0 : Int) <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : ((0 : Int) <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "distanceToMinimum" ) )) # Int |->_)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** ((( &( "currentHeight" ) )) # Int |-> ((Znth k sorted_h (0 : Int))))
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** ((( &( "index" ) )) # Int |-> ((Znth k sorted_i (0 : Int))))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= INT_MAX) ”

noncomputable def maxAreaNLogN_safety_wit_12_split_goal_2 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : ((0 : Int) <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : ((0 : Int) <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "distanceToMinimum" ) )) # Int |->_)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** ((( &( "currentHeight" ) )) # Int |-> ((Znth k sorted_h (0 : Int))))
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** ((( &( "index" ) )) # Int |-> ((Znth k sorted_i (0 : Int))))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((INT_MIN) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ”

noncomputable def maxAreaNLogN_safety_wit_13 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : ((0 : Int) <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : ((0 : Int) <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "distanceToMaximum" ) )) # Int |->_)
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (((Znth k sorted_i (0 : Int)) - minimumIndex)))
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** ((( &( "currentHeight" ) )) # Int |-> ((Znth k sorted_h (0 : Int))))
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** ((( &( "index" ) )) # Int |-> ((Znth k sorted_i (0 : Int))))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ”
) ∨
(
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : ((0 : Int) <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : ((0 : Int) <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "distanceToMaximum" ) )) # Int |->_)
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (((Znth k sorted_i (0 : Int)) - minimumIndex)))
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** ((( &( "currentHeight" ) )) # Int |-> ((Znth k sorted_h (0 : Int))))
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** ((( &( "index" ) )) # Int |-> ((Znth k sorted_i (0 : Int))))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ”
)

noncomputable def maxAreaNLogN_safety_wit_13_split_goal_1 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : ((0 : Int) <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : ((0 : Int) <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "distanceToMaximum" ) )) # Int |->_)
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (((Znth k sorted_i (0 : Int)) - minimumIndex)))
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** ((( &( "currentHeight" ) )) # Int |-> ((Znth k sorted_h (0 : Int))))
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** ((( &( "index" ) )) # Int |-> ((Znth k sorted_i (0 : Int))))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= INT_MAX) ”

noncomputable def maxAreaNLogN_safety_wit_13_split_goal_2 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : ((0 : Int) <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : ((0 : Int) <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "distanceToMaximum" ) )) # Int |->_)
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (((Znth k sorted_i (0 : Int)) - minimumIndex)))
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** ((( &( "currentHeight" ) )) # Int |-> ((Znth k sorted_h (0 : Int))))
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** ((( &( "index" ) )) # Int |-> ((Znth k sorted_i (0 : Int))))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((INT_MIN) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ”

noncomputable def maxAreaNLogN_safety_wit_14 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : ((0 : Int) <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : ((0 : Int) <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "distanceToMaximum" ) )) # Int |-> ((maximumIndex - (Znth k sorted_i (0 : Int)))))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (((Znth k sorted_i (0 : Int)) - minimumIndex)))
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** ((( &( "currentHeight" ) )) # Int |-> ((Znth k sorted_h (0 : Int))))
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** ((( &( "index" ) )) # Int |-> ((Znth k sorted_i (0 : Int))))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def maxAreaNLogN_safety_wit_15 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (((Znth k sorted_i (0 : Int)) - minimumIndex) < (0 : Int))) (PreH2 : (k < heightSize)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k <= heightSize)) (PreH8 : ((0 : Int) <= minimumIndex)) (PreH9 : (minimumIndex <= maximumIndex)) (PreH10 : (maximumIndex < heightSize)) (PreH11 : ((0 : Int) <= maximumArea)) (PreH12 : (maximumArea <= 999990000)) (PreH13 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH14 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH15 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "distanceToMaximum" ) )) # Int |-> ((maximumIndex - (Znth k sorted_i (0 : Int)))))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (((Znth k sorted_i (0 : Int)) - minimumIndex)))
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** ((( &( "currentHeight" ) )) # Int |-> ((Znth k sorted_h (0 : Int))))
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** ((( &( "index" ) )) # Int |-> ((Znth k sorted_i (0 : Int))))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) ≠ (INT_MIN)) ”

noncomputable def maxAreaNLogN_safety_wit_16 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (((Znth k sorted_i (0 : Int)) - minimumIndex) < (0 : Int))) (PreH2 : (k < heightSize)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k <= heightSize)) (PreH8 : ((0 : Int) <= minimumIndex)) (PreH9 : (minimumIndex <= maximumIndex)) (PreH10 : (maximumIndex < heightSize)) (PreH11 : ((0 : Int) <= maximumArea)) (PreH12 : (maximumArea <= 999990000)) (PreH13 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH14 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH15 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "distanceToMaximum" ) )) # Int |-> ((maximumIndex - (Znth k sorted_i (0 : Int)))))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> ((-((Znth k sorted_i (0 : Int)) - minimumIndex))))
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** ((( &( "currentHeight" ) )) # Int |-> ((Znth k sorted_h (0 : Int))))
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** ((( &( "index" ) )) # Int |-> ((Znth k sorted_i (0 : Int))))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def maxAreaNLogN_safety_wit_17 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (((Znth k sorted_i (0 : Int)) - minimumIndex) >= (0 : Int))) (PreH2 : (k < heightSize)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k <= heightSize)) (PreH8 : ((0 : Int) <= minimumIndex)) (PreH9 : (minimumIndex <= maximumIndex)) (PreH10 : (maximumIndex < heightSize)) (PreH11 : ((0 : Int) <= maximumArea)) (PreH12 : (maximumArea <= 999990000)) (PreH13 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH14 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH15 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "distanceToMaximum" ) )) # Int |-> ((maximumIndex - (Znth k sorted_i (0 : Int)))))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (((Znth k sorted_i (0 : Int)) - minimumIndex)))
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** ((( &( "currentHeight" ) )) # Int |-> ((Znth k sorted_h (0 : Int))))
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** ((( &( "index" ) )) # Int |-> ((Znth k sorted_i (0 : Int))))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def maxAreaNLogN_safety_wit_18 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : ((maximumIndex - (Znth k sorted_i (0 : Int))) < (0 : Int))) (PreH2 : (((Znth k sorted_i (0 : Int)) - minimumIndex) < (0 : Int))) (PreH3 : (k < heightSize)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k <= heightSize)) (PreH9 : ((0 : Int) <= minimumIndex)) (PreH10 : (minimumIndex <= maximumIndex)) (PreH11 : (maximumIndex < heightSize)) (PreH12 : ((0 : Int) <= maximumArea)) (PreH13 : (maximumArea <= 999990000)) (PreH14 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH15 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH16 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "distanceToMaximum" ) )) # Int |-> ((maximumIndex - (Znth k sorted_i (0 : Int)))))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> ((-((Znth k sorted_i (0 : Int)) - minimumIndex))))
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** ((( &( "currentHeight" ) )) # Int |-> ((Znth k sorted_h (0 : Int))))
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** ((( &( "index" ) )) # Int |-> ((Znth k sorted_i (0 : Int))))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_19 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : ((maximumIndex - (Znth k sorted_i (0 : Int))) < (0 : Int))) (PreH2 : (((Znth k sorted_i (0 : Int)) - minimumIndex) >= (0 : Int))) (PreH3 : (k < heightSize)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k <= heightSize)) (PreH9 : ((0 : Int) <= minimumIndex)) (PreH10 : (minimumIndex <= maximumIndex)) (PreH11 : (maximumIndex < heightSize)) (PreH12 : ((0 : Int) <= maximumArea)) (PreH13 : (maximumArea <= 999990000)) (PreH14 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH15 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH16 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "distanceToMaximum" ) )) # Int |-> ((maximumIndex - (Znth k sorted_i (0 : Int)))))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (((Znth k sorted_i (0 : Int)) - minimumIndex)))
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** ((( &( "currentHeight" ) )) # Int |-> ((Znth k sorted_h (0 : Int))))
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** ((( &( "index" ) )) # Int |-> ((Znth k sorted_i (0 : Int))))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) ≠ (INT_MIN)) ”

noncomputable def maxAreaNLogN_safety_wit_20 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : ((-((Znth k sorted_i (0 : Int)) - minimumIndex)) > (maximumIndex - (Znth k sorted_i (0 : Int))))) (PreH2 : ((maximumIndex - (Znth k sorted_i (0 : Int))) >= (0 : Int))) (PreH3 : (((Znth k sorted_i (0 : Int)) - minimumIndex) < (0 : Int))) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Int) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : ((0 : Int) <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : ((0 : Int) <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "width" ) )) # Int |->_)
  ** ((( &( "distanceToMaximum" ) )) # Int |-> ((maximumIndex - (Znth k sorted_i (0 : Int)))))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> ((-((Znth k sorted_i (0 : Int)) - minimumIndex))))
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** ((( &( "currentHeight" ) )) # Int |-> ((Znth k sorted_h (0 : Int))))
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** ((( &( "index" ) )) # Int |-> ((Znth k sorted_i (0 : Int))))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_21 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (1 <= k)) (PreH5 : (k < heightSize)) (PreH6 : (index = (Znth k sorted_i (0 : Int)))) (PreH7 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH8 : (currentHeight = (Znth index l (0 : Int)))) (PreH9 : ((0 : Int) <= index)) (PreH10 : (index < heightSize)) (PreH11 : ((0 : Int) <= minimumIndex)) (PreH12 : (minimumIndex <= maximumIndex)) (PreH13 : (maximumIndex < heightSize)) (PreH14 : ((0 : Int) <= currentHeight)) (PreH15 : (currentHeight <= 10000)) (PreH16 : ((0 : Int) <= distanceToMinimum)) (PreH17 : (distanceToMinimum <= 99999)) (PreH18 : ((0 : Int) <= distanceToMaximum)) (PreH19 : (distanceToMaximum <= 99999)) (PreH20 : (distanceToMinimum = (minimumIndex - index))) (PreH21 : (distanceToMaximum = (maximumIndex - index))) (PreH22 : (distanceToMinimum <= width)) (PreH23 : (distanceToMaximum <= width)) (PreH24 : (width = distanceToMaximum)) (PreH25 : ((0 : Int) <= width)) (PreH26 : (width <= 99999)) (PreH27 : ((0 : Int) <= maximumArea)) (PreH28 : (maximumArea <= 999990000)) (PreH29 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH30 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH31 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |->_)
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((width * currentHeight) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (width * currentHeight)) ”

noncomputable def maxAreaNLogN_safety_wit_22 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (1 <= k)) (PreH5 : (k < heightSize)) (PreH6 : (index = (Znth k sorted_i (0 : Int)))) (PreH7 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH8 : (currentHeight = (Znth index l (0 : Int)))) (PreH9 : ((0 : Int) <= index)) (PreH10 : (index < heightSize)) (PreH11 : ((0 : Int) <= minimumIndex)) (PreH12 : (minimumIndex <= maximumIndex)) (PreH13 : (maximumIndex < heightSize)) (PreH14 : ((0 : Int) <= currentHeight)) (PreH15 : (currentHeight <= 10000)) (PreH16 : ((0 : Int) <= distanceToMinimum)) (PreH17 : (distanceToMinimum <= 99999)) (PreH18 : ((0 : Int) <= distanceToMaximum)) (PreH19 : (distanceToMaximum <= 99999)) (PreH20 : (distanceToMinimum = (minimumIndex - index))) (PreH21 : (distanceToMaximum = (maximumIndex - index))) (PreH22 : (distanceToMinimum <= width)) (PreH23 : (distanceToMaximum <= width)) (PreH24 : (width = distanceToMinimum)) (PreH25 : ((0 : Int) <= width)) (PreH26 : (width <= 99999)) (PreH27 : ((0 : Int) <= maximumArea)) (PreH28 : (maximumArea <= 999990000)) (PreH29 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH30 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH31 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |->_)
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((width * currentHeight) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (width * currentHeight)) ”

noncomputable def maxAreaNLogN_safety_wit_23 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (1 <= k)) (PreH5 : (k < heightSize)) (PreH6 : (index = (Znth k sorted_i (0 : Int)))) (PreH7 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH8 : (currentHeight = (Znth index l (0 : Int)))) (PreH9 : ((0 : Int) <= index)) (PreH10 : (index < heightSize)) (PreH11 : ((0 : Int) <= minimumIndex)) (PreH12 : (minimumIndex <= maximumIndex)) (PreH13 : (maximumIndex < heightSize)) (PreH14 : ((0 : Int) <= currentHeight)) (PreH15 : (currentHeight <= 10000)) (PreH16 : ((0 : Int) <= distanceToMinimum)) (PreH17 : (distanceToMinimum <= 99999)) (PreH18 : ((0 : Int) <= distanceToMaximum)) (PreH19 : (distanceToMaximum <= 99999)) (PreH20 : (distanceToMinimum = (minimumIndex - index))) (PreH21 : (distanceToMaximum = (index - maximumIndex))) (PreH22 : (distanceToMinimum <= width)) (PreH23 : (distanceToMaximum <= width)) (PreH24 : (width = distanceToMaximum)) (PreH25 : ((0 : Int) <= width)) (PreH26 : (width <= 99999)) (PreH27 : ((0 : Int) <= maximumArea)) (PreH28 : (maximumArea <= 999990000)) (PreH29 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH30 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH31 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |->_)
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((width * currentHeight) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (width * currentHeight)) ”

noncomputable def maxAreaNLogN_safety_wit_24 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (1 <= k)) (PreH5 : (k < heightSize)) (PreH6 : (index = (Znth k sorted_i (0 : Int)))) (PreH7 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH8 : (currentHeight = (Znth index l (0 : Int)))) (PreH9 : ((0 : Int) <= index)) (PreH10 : (index < heightSize)) (PreH11 : ((0 : Int) <= minimumIndex)) (PreH12 : (minimumIndex <= maximumIndex)) (PreH13 : (maximumIndex < heightSize)) (PreH14 : ((0 : Int) <= currentHeight)) (PreH15 : (currentHeight <= 10000)) (PreH16 : ((0 : Int) <= distanceToMinimum)) (PreH17 : (distanceToMinimum <= 99999)) (PreH18 : ((0 : Int) <= distanceToMaximum)) (PreH19 : (distanceToMaximum <= 99999)) (PreH20 : (distanceToMinimum = (minimumIndex - index))) (PreH21 : (distanceToMaximum = (index - maximumIndex))) (PreH22 : (distanceToMinimum <= width)) (PreH23 : (distanceToMaximum <= width)) (PreH24 : (width = distanceToMinimum)) (PreH25 : ((0 : Int) <= width)) (PreH26 : (width <= 99999)) (PreH27 : ((0 : Int) <= maximumArea)) (PreH28 : (maximumArea <= 999990000)) (PreH29 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH30 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH31 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |->_)
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((width * currentHeight) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (width * currentHeight)) ”

noncomputable def maxAreaNLogN_safety_wit_25 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (1 <= k)) (PreH5 : (k < heightSize)) (PreH6 : (index = (Znth k sorted_i (0 : Int)))) (PreH7 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH8 : (currentHeight = (Znth index l (0 : Int)))) (PreH9 : ((0 : Int) <= index)) (PreH10 : (index < heightSize)) (PreH11 : ((0 : Int) <= minimumIndex)) (PreH12 : (minimumIndex <= maximumIndex)) (PreH13 : (maximumIndex < heightSize)) (PreH14 : ((0 : Int) <= currentHeight)) (PreH15 : (currentHeight <= 10000)) (PreH16 : ((0 : Int) <= distanceToMinimum)) (PreH17 : (distanceToMinimum <= 99999)) (PreH18 : ((0 : Int) <= distanceToMaximum)) (PreH19 : (distanceToMaximum <= 99999)) (PreH20 : (distanceToMinimum = (index - minimumIndex))) (PreH21 : (distanceToMaximum = (maximumIndex - index))) (PreH22 : (distanceToMinimum <= width)) (PreH23 : (distanceToMaximum <= width)) (PreH24 : (width = distanceToMaximum)) (PreH25 : ((0 : Int) <= width)) (PreH26 : (width <= 99999)) (PreH27 : ((0 : Int) <= maximumArea)) (PreH28 : (maximumArea <= 999990000)) (PreH29 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH30 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH31 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |->_)
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((width * currentHeight) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (width * currentHeight)) ”

noncomputable def maxAreaNLogN_safety_wit_26 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (1 <= k)) (PreH5 : (k < heightSize)) (PreH6 : (index = (Znth k sorted_i (0 : Int)))) (PreH7 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH8 : (currentHeight = (Znth index l (0 : Int)))) (PreH9 : ((0 : Int) <= index)) (PreH10 : (index < heightSize)) (PreH11 : ((0 : Int) <= minimumIndex)) (PreH12 : (minimumIndex <= maximumIndex)) (PreH13 : (maximumIndex < heightSize)) (PreH14 : ((0 : Int) <= currentHeight)) (PreH15 : (currentHeight <= 10000)) (PreH16 : ((0 : Int) <= distanceToMinimum)) (PreH17 : (distanceToMinimum <= 99999)) (PreH18 : ((0 : Int) <= distanceToMaximum)) (PreH19 : (distanceToMaximum <= 99999)) (PreH20 : (distanceToMinimum = (index - minimumIndex))) (PreH21 : (distanceToMaximum = (maximumIndex - index))) (PreH22 : (distanceToMinimum <= width)) (PreH23 : (distanceToMaximum <= width)) (PreH24 : (width = distanceToMinimum)) (PreH25 : ((0 : Int) <= width)) (PreH26 : (width <= 99999)) (PreH27 : ((0 : Int) <= maximumArea)) (PreH28 : (maximumArea <= 999990000)) (PreH29 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH30 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH31 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |->_)
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((width * currentHeight) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (width * currentHeight)) ”

noncomputable def maxAreaNLogN_safety_wit_27 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (1 <= k)) (PreH5 : (k < heightSize)) (PreH6 : (index = (Znth k sorted_i (0 : Int)))) (PreH7 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH8 : (currentHeight = (Znth index l (0 : Int)))) (PreH9 : ((0 : Int) <= index)) (PreH10 : (index < heightSize)) (PreH11 : ((0 : Int) <= minimumIndex)) (PreH12 : (minimumIndex <= maximumIndex)) (PreH13 : (maximumIndex < heightSize)) (PreH14 : ((0 : Int) <= currentHeight)) (PreH15 : (currentHeight <= 10000)) (PreH16 : ((0 : Int) <= distanceToMinimum)) (PreH17 : (distanceToMinimum <= 99999)) (PreH18 : ((0 : Int) <= distanceToMaximum)) (PreH19 : (distanceToMaximum <= 99999)) (PreH20 : (distanceToMinimum = (index - minimumIndex))) (PreH21 : (distanceToMaximum = (index - maximumIndex))) (PreH22 : (distanceToMinimum <= width)) (PreH23 : (distanceToMaximum <= width)) (PreH24 : (width = distanceToMaximum)) (PreH25 : ((0 : Int) <= width)) (PreH26 : (width <= 99999)) (PreH27 : ((0 : Int) <= maximumArea)) (PreH28 : (maximumArea <= 999990000)) (PreH29 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH30 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH31 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |->_)
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((width * currentHeight) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (width * currentHeight)) ”

noncomputable def maxAreaNLogN_safety_wit_28 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (1 <= k)) (PreH5 : (k < heightSize)) (PreH6 : (index = (Znth k sorted_i (0 : Int)))) (PreH7 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH8 : (currentHeight = (Znth index l (0 : Int)))) (PreH9 : ((0 : Int) <= index)) (PreH10 : (index < heightSize)) (PreH11 : ((0 : Int) <= minimumIndex)) (PreH12 : (minimumIndex <= maximumIndex)) (PreH13 : (maximumIndex < heightSize)) (PreH14 : ((0 : Int) <= currentHeight)) (PreH15 : (currentHeight <= 10000)) (PreH16 : ((0 : Int) <= distanceToMinimum)) (PreH17 : (distanceToMinimum <= 99999)) (PreH18 : ((0 : Int) <= distanceToMaximum)) (PreH19 : (distanceToMaximum <= 99999)) (PreH20 : (distanceToMinimum = (index - minimumIndex))) (PreH21 : (distanceToMaximum = (index - maximumIndex))) (PreH22 : (distanceToMinimum <= width)) (PreH23 : (distanceToMaximum <= width)) (PreH24 : (width = distanceToMinimum)) (PreH25 : ((0 : Int) <= width)) (PreH26 : (width <= 99999)) (PreH27 : ((0 : Int) <= maximumArea)) (PreH28 : (maximumArea <= 999990000)) (PreH29 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH30 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH31 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |->_)
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((width * currentHeight) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (width * currentHeight)) ”

noncomputable def maxAreaNLogN_safety_wit_29 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight) > maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i (0 : Int)))) (PreH9 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH10 : (currentHeight = (Znth index l (0 : Int)))) (PreH11 : ((0 : Int) <= index)) (PreH12 : (index < heightSize)) (PreH13 : ((0 : Int) <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : ((0 : Int) <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : ((0 : Int) <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : ((0 : Int) <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (minimumIndex - index))) (PreH23 : (distanceToMaximum = (index - maximumIndex))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMaximum)) (PreH27 : ((0 : Int) <= width)) (PreH28 : (width <= 99999)) (PreH29 : ((0 : Int) <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_30 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight) > maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i (0 : Int)))) (PreH9 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH10 : (currentHeight = (Znth index l (0 : Int)))) (PreH11 : ((0 : Int) <= index)) (PreH12 : (index < heightSize)) (PreH13 : ((0 : Int) <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : ((0 : Int) <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : ((0 : Int) <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : ((0 : Int) <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (minimumIndex - index))) (PreH23 : (distanceToMaximum = (index - maximumIndex))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMinimum)) (PreH27 : ((0 : Int) <= width)) (PreH28 : (width <= 99999)) (PreH29 : ((0 : Int) <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_31 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight) > maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i (0 : Int)))) (PreH9 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH10 : (currentHeight = (Znth index l (0 : Int)))) (PreH11 : ((0 : Int) <= index)) (PreH12 : (index < heightSize)) (PreH13 : ((0 : Int) <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : ((0 : Int) <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : ((0 : Int) <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : ((0 : Int) <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (index - minimumIndex))) (PreH23 : (distanceToMaximum = (maximumIndex - index))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMaximum)) (PreH27 : ((0 : Int) <= width)) (PreH28 : (width <= 99999)) (PreH29 : ((0 : Int) <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_32 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight) > maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i (0 : Int)))) (PreH9 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH10 : (currentHeight = (Znth index l (0 : Int)))) (PreH11 : ((0 : Int) <= index)) (PreH12 : (index < heightSize)) (PreH13 : ((0 : Int) <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : ((0 : Int) <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : ((0 : Int) <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : ((0 : Int) <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (index - minimumIndex))) (PreH23 : (distanceToMaximum = (maximumIndex - index))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMinimum)) (PreH27 : ((0 : Int) <= width)) (PreH28 : (width <= 99999)) (PreH29 : ((0 : Int) <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_33 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight) > maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i (0 : Int)))) (PreH9 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH10 : (currentHeight = (Znth index l (0 : Int)))) (PreH11 : ((0 : Int) <= index)) (PreH12 : (index < heightSize)) (PreH13 : ((0 : Int) <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : ((0 : Int) <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : ((0 : Int) <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : ((0 : Int) <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (index - minimumIndex))) (PreH23 : (distanceToMaximum = (index - maximumIndex))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMaximum)) (PreH27 : ((0 : Int) <= width)) (PreH28 : (width <= 99999)) (PreH29 : ((0 : Int) <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_34 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight) > maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i (0 : Int)))) (PreH9 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH10 : (currentHeight = (Znth index l (0 : Int)))) (PreH11 : ((0 : Int) <= index)) (PreH12 : (index < heightSize)) (PreH13 : ((0 : Int) <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : ((0 : Int) <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : ((0 : Int) <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : ((0 : Int) <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (index - minimumIndex))) (PreH23 : (distanceToMaximum = (index - maximumIndex))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMinimum)) (PreH27 : ((0 : Int) <= width)) (PreH28 : (width <= 99999)) (PreH29 : ((0 : Int) <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_35 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight) <= maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i (0 : Int)))) (PreH9 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH10 : (currentHeight = (Znth index l (0 : Int)))) (PreH11 : ((0 : Int) <= index)) (PreH12 : (index < heightSize)) (PreH13 : ((0 : Int) <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : ((0 : Int) <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : ((0 : Int) <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : ((0 : Int) <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (minimumIndex - index))) (PreH23 : (distanceToMaximum = (index - maximumIndex))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMaximum)) (PreH27 : ((0 : Int) <= width)) (PreH28 : (width <= 99999)) (PreH29 : ((0 : Int) <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_36 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight) <= maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i (0 : Int)))) (PreH9 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH10 : (currentHeight = (Znth index l (0 : Int)))) (PreH11 : ((0 : Int) <= index)) (PreH12 : (index < heightSize)) (PreH13 : ((0 : Int) <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : ((0 : Int) <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : ((0 : Int) <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : ((0 : Int) <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (minimumIndex - index))) (PreH23 : (distanceToMaximum = (index - maximumIndex))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMinimum)) (PreH27 : ((0 : Int) <= width)) (PreH28 : (width <= 99999)) (PreH29 : ((0 : Int) <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_37 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight) <= maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i (0 : Int)))) (PreH9 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH10 : (currentHeight = (Znth index l (0 : Int)))) (PreH11 : ((0 : Int) <= index)) (PreH12 : (index < heightSize)) (PreH13 : ((0 : Int) <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : ((0 : Int) <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : ((0 : Int) <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : ((0 : Int) <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (index - minimumIndex))) (PreH23 : (distanceToMaximum = (maximumIndex - index))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMaximum)) (PreH27 : ((0 : Int) <= width)) (PreH28 : (width <= 99999)) (PreH29 : ((0 : Int) <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_38 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight) <= maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i (0 : Int)))) (PreH9 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH10 : (currentHeight = (Znth index l (0 : Int)))) (PreH11 : ((0 : Int) <= index)) (PreH12 : (index < heightSize)) (PreH13 : ((0 : Int) <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : ((0 : Int) <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : ((0 : Int) <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : ((0 : Int) <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (index - minimumIndex))) (PreH23 : (distanceToMaximum = (maximumIndex - index))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMinimum)) (PreH27 : ((0 : Int) <= width)) (PreH28 : (width <= 99999)) (PreH29 : ((0 : Int) <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_39 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight) <= maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i (0 : Int)))) (PreH9 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH10 : (currentHeight = (Znth index l (0 : Int)))) (PreH11 : ((0 : Int) <= index)) (PreH12 : (index < heightSize)) (PreH13 : ((0 : Int) <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : ((0 : Int) <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : ((0 : Int) <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : ((0 : Int) <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (index - minimumIndex))) (PreH23 : (distanceToMaximum = (index - maximumIndex))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMaximum)) (PreH27 : ((0 : Int) <= width)) (PreH28 : (width <= 99999)) (PreH29 : ((0 : Int) <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_40 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight) <= maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i (0 : Int)))) (PreH9 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH10 : (currentHeight = (Znth index l (0 : Int)))) (PreH11 : ((0 : Int) <= index)) (PreH12 : (index < heightSize)) (PreH13 : ((0 : Int) <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : ((0 : Int) <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : ((0 : Int) <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : ((0 : Int) <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (index - minimumIndex))) (PreH23 : (distanceToMaximum = (index - maximumIndex))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMinimum)) (PreH27 : ((0 : Int) <= width)) (PreH28 : (width <= 99999)) (PreH29 : ((0 : Int) <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_41 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index > maximumIndex)) (PreH2 : (distanceToMaximum = distanceToMaximum)) (PreH3 : (distanceToMinimum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight) <= INT_MAX)) (PreH11 : (distanceToMinimum >= INT_MIN)) (PreH12 : (maximumIndex >= INT_MIN)) (PreH13 : (minimumIndex >= INT_MIN)) (PreH14 : (currentHeight >= INT_MIN)) (PreH15 : (index >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (heightSize >= INT_MIN)) (PreH18 : ((width * currentHeight) >= INT_MIN)) (PreH19 : (index < minimumIndex)) (PreH20 : ((width * currentHeight) > maximumArea)) (PreH21 : (2 <= heightSize)) (PreH22 : (heightSize <= 100000)) (PreH23 : (((@Zlength Int) (l)) = heightSize)) (PreH24 : (1 <= k)) (PreH25 : (k < heightSize)) (PreH26 : (index = (Znth k sorted_i (0 : Int)))) (PreH27 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH28 : (currentHeight = (Znth index l (0 : Int)))) (PreH29 : ((0 : Int) <= index)) (PreH30 : (index < heightSize)) (PreH31 : ((0 : Int) <= minimumIndex)) (PreH32 : (minimumIndex <= maximumIndex)) (PreH33 : (maximumIndex < heightSize)) (PreH34 : ((0 : Int) <= currentHeight)) (PreH35 : (currentHeight <= 10000)) (PreH36 : ((0 : Int) <= distanceToMinimum)) (PreH37 : (distanceToMinimum <= 99999)) (PreH38 : ((0 : Int) <= distanceToMaximum)) (PreH39 : (distanceToMaximum <= 99999)) (PreH40 : (distanceToMinimum = (minimumIndex - index))) (PreH41 : (distanceToMaximum = (maximumIndex - index))) (PreH42 : (distanceToMinimum <= width)) (PreH43 : (distanceToMaximum <= width)) (PreH44 : (width = distanceToMaximum)) (PreH45 : ((0 : Int) <= width)) (PreH46 : (width <= 99999)) (PreH47 : ((0 : Int) <= maximumArea)) (PreH48 : (maximumArea <= 999990000)) (PreH49 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH50 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH51 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (index))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_42 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index > maximumIndex)) (PreH2 : (distanceToMaximum = distanceToMaximum)) (PreH3 : (distanceToMinimum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight) <= INT_MAX)) (PreH11 : (distanceToMinimum >= INT_MIN)) (PreH12 : (maximumIndex >= INT_MIN)) (PreH13 : (minimumIndex >= INT_MIN)) (PreH14 : (currentHeight >= INT_MIN)) (PreH15 : (index >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (heightSize >= INT_MIN)) (PreH18 : ((width * currentHeight) >= INT_MIN)) (PreH19 : (index < minimumIndex)) (PreH20 : ((width * currentHeight) > maximumArea)) (PreH21 : (2 <= heightSize)) (PreH22 : (heightSize <= 100000)) (PreH23 : (((@Zlength Int) (l)) = heightSize)) (PreH24 : (1 <= k)) (PreH25 : (k < heightSize)) (PreH26 : (index = (Znth k sorted_i (0 : Int)))) (PreH27 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH28 : (currentHeight = (Znth index l (0 : Int)))) (PreH29 : ((0 : Int) <= index)) (PreH30 : (index < heightSize)) (PreH31 : ((0 : Int) <= minimumIndex)) (PreH32 : (minimumIndex <= maximumIndex)) (PreH33 : (maximumIndex < heightSize)) (PreH34 : ((0 : Int) <= currentHeight)) (PreH35 : (currentHeight <= 10000)) (PreH36 : ((0 : Int) <= distanceToMinimum)) (PreH37 : (distanceToMinimum <= 99999)) (PreH38 : ((0 : Int) <= distanceToMaximum)) (PreH39 : (distanceToMaximum <= 99999)) (PreH40 : (distanceToMinimum = (minimumIndex - index))) (PreH41 : (distanceToMaximum = (maximumIndex - index))) (PreH42 : (distanceToMinimum <= width)) (PreH43 : (distanceToMaximum <= width)) (PreH44 : (width = distanceToMinimum)) (PreH45 : ((0 : Int) <= width)) (PreH46 : (width <= 99999)) (PreH47 : ((0 : Int) <= maximumArea)) (PreH48 : (maximumArea <= 999990000)) (PreH49 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH50 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH51 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (index))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_43 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index > maximumIndex)) (PreH2 : (distanceToMaximum = distanceToMaximum)) (PreH3 : (maximumArea <= INT_MAX)) (PreH4 : (distanceToMinimum <= INT_MAX)) (PreH5 : (maximumIndex <= INT_MAX)) (PreH6 : (minimumIndex <= INT_MAX)) (PreH7 : (currentHeight <= INT_MAX)) (PreH8 : (index <= INT_MAX)) (PreH9 : (k <= INT_MAX)) (PreH10 : (heightSize <= INT_MAX)) (PreH11 : ((width * currentHeight) <= INT_MAX)) (PreH12 : (maximumArea >= INT_MIN)) (PreH13 : (distanceToMinimum >= INT_MIN)) (PreH14 : (maximumIndex >= INT_MIN)) (PreH15 : (minimumIndex >= INT_MIN)) (PreH16 : (currentHeight >= INT_MIN)) (PreH17 : (index >= INT_MIN)) (PreH18 : (k >= INT_MIN)) (PreH19 : (heightSize >= INT_MIN)) (PreH20 : ((width * currentHeight) >= INT_MIN)) (PreH21 : (index < minimumIndex)) (PreH22 : ((width * currentHeight) <= maximumArea)) (PreH23 : (2 <= heightSize)) (PreH24 : (heightSize <= 100000)) (PreH25 : (((@Zlength Int) (l)) = heightSize)) (PreH26 : (1 <= k)) (PreH27 : (k < heightSize)) (PreH28 : (index = (Znth k sorted_i (0 : Int)))) (PreH29 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH30 : (currentHeight = (Znth index l (0 : Int)))) (PreH31 : ((0 : Int) <= index)) (PreH32 : (index < heightSize)) (PreH33 : ((0 : Int) <= minimumIndex)) (PreH34 : (minimumIndex <= maximumIndex)) (PreH35 : (maximumIndex < heightSize)) (PreH36 : ((0 : Int) <= currentHeight)) (PreH37 : (currentHeight <= 10000)) (PreH38 : ((0 : Int) <= distanceToMinimum)) (PreH39 : (distanceToMinimum <= 99999)) (PreH40 : ((0 : Int) <= distanceToMaximum)) (PreH41 : (distanceToMaximum <= 99999)) (PreH42 : (distanceToMinimum = (minimumIndex - index))) (PreH43 : (distanceToMaximum = (maximumIndex - index))) (PreH44 : (distanceToMinimum <= width)) (PreH45 : (distanceToMaximum <= width)) (PreH46 : (width = distanceToMaximum)) (PreH47 : ((0 : Int) <= width)) (PreH48 : (width <= 99999)) (PreH49 : ((0 : Int) <= maximumArea)) (PreH50 : (maximumArea <= 999990000)) (PreH51 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH52 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH53 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (index))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_44 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index > maximumIndex)) (PreH2 : (distanceToMaximum = distanceToMaximum)) (PreH3 : (maximumArea <= INT_MAX)) (PreH4 : (distanceToMinimum <= INT_MAX)) (PreH5 : (maximumIndex <= INT_MAX)) (PreH6 : (minimumIndex <= INT_MAX)) (PreH7 : (currentHeight <= INT_MAX)) (PreH8 : (index <= INT_MAX)) (PreH9 : (k <= INT_MAX)) (PreH10 : (heightSize <= INT_MAX)) (PreH11 : ((width * currentHeight) <= INT_MAX)) (PreH12 : (maximumArea >= INT_MIN)) (PreH13 : (distanceToMinimum >= INT_MIN)) (PreH14 : (maximumIndex >= INT_MIN)) (PreH15 : (minimumIndex >= INT_MIN)) (PreH16 : (currentHeight >= INT_MIN)) (PreH17 : (index >= INT_MIN)) (PreH18 : (k >= INT_MIN)) (PreH19 : (heightSize >= INT_MIN)) (PreH20 : ((width * currentHeight) >= INT_MIN)) (PreH21 : (index < minimumIndex)) (PreH22 : ((width * currentHeight) <= maximumArea)) (PreH23 : (2 <= heightSize)) (PreH24 : (heightSize <= 100000)) (PreH25 : (((@Zlength Int) (l)) = heightSize)) (PreH26 : (1 <= k)) (PreH27 : (k < heightSize)) (PreH28 : (index = (Znth k sorted_i (0 : Int)))) (PreH29 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH30 : (currentHeight = (Znth index l (0 : Int)))) (PreH31 : ((0 : Int) <= index)) (PreH32 : (index < heightSize)) (PreH33 : ((0 : Int) <= minimumIndex)) (PreH34 : (minimumIndex <= maximumIndex)) (PreH35 : (maximumIndex < heightSize)) (PreH36 : ((0 : Int) <= currentHeight)) (PreH37 : (currentHeight <= 10000)) (PreH38 : ((0 : Int) <= distanceToMinimum)) (PreH39 : (distanceToMinimum <= 99999)) (PreH40 : ((0 : Int) <= distanceToMaximum)) (PreH41 : (distanceToMaximum <= 99999)) (PreH42 : (distanceToMinimum = (minimumIndex - index))) (PreH43 : (distanceToMaximum = (maximumIndex - index))) (PreH44 : (distanceToMinimum <= width)) (PreH45 : (distanceToMaximum <= width)) (PreH46 : (width = distanceToMinimum)) (PreH47 : ((0 : Int) <= width)) (PreH48 : (width <= 99999)) (PreH49 : ((0 : Int) <= maximumArea)) (PreH50 : (maximumArea <= 999990000)) (PreH51 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH52 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH53 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (index))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_45 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_46 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_47 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_48 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_49 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_50 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_51 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_52 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_53 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_54 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_55 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_56 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ False ”

noncomputable def maxAreaNLogN_safety_wit_57 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (distanceToMinimum = distanceToMinimum)) (PreH2 : (distanceToMaximum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight) <= INT_MAX)) (PreH10 : (distanceToMaximum >= INT_MIN)) (PreH11 : (maximumIndex >= INT_MIN)) (PreH12 : (minimumIndex >= INT_MIN)) (PreH13 : (currentHeight >= INT_MIN)) (PreH14 : (index >= INT_MIN)) (PreH15 : (k >= INT_MIN)) (PreH16 : (heightSize >= INT_MIN)) (PreH17 : ((width * currentHeight) >= INT_MIN)) (PreH18 : (index > maximumIndex)) (PreH19 : (index >= minimumIndex)) (PreH20 : ((width * currentHeight) > maximumArea)) (PreH21 : (2 <= heightSize)) (PreH22 : (heightSize <= 100000)) (PreH23 : (((@Zlength Int) (l)) = heightSize)) (PreH24 : (1 <= k)) (PreH25 : (k < heightSize)) (PreH26 : (index = (Znth k sorted_i (0 : Int)))) (PreH27 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH28 : (currentHeight = (Znth index l (0 : Int)))) (PreH29 : ((0 : Int) <= index)) (PreH30 : (index < heightSize)) (PreH31 : ((0 : Int) <= minimumIndex)) (PreH32 : (minimumIndex <= maximumIndex)) (PreH33 : (maximumIndex < heightSize)) (PreH34 : ((0 : Int) <= currentHeight)) (PreH35 : (currentHeight <= 10000)) (PreH36 : ((0 : Int) <= distanceToMinimum)) (PreH37 : (distanceToMinimum <= 99999)) (PreH38 : ((0 : Int) <= distanceToMaximum)) (PreH39 : (distanceToMaximum <= 99999)) (PreH40 : (distanceToMinimum = (index - minimumIndex))) (PreH41 : (distanceToMaximum = (index - maximumIndex))) (PreH42 : (distanceToMinimum <= width)) (PreH43 : (distanceToMaximum <= width)) (PreH44 : (width = distanceToMaximum)) (PreH45 : ((0 : Int) <= width)) (PreH46 : (width <= 99999)) (PreH47 : ((0 : Int) <= maximumArea)) (PreH48 : (maximumArea <= 999990000)) (PreH49 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH50 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH51 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (index))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_safety_wit_58 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (distanceToMinimum = distanceToMinimum)) (PreH2 : (distanceToMaximum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight) <= INT_MAX)) (PreH10 : (distanceToMaximum >= INT_MIN)) (PreH11 : (maximumIndex >= INT_MIN)) (PreH12 : (minimumIndex >= INT_MIN)) (PreH13 : (currentHeight >= INT_MIN)) (PreH14 : (index >= INT_MIN)) (PreH15 : (k >= INT_MIN)) (PreH16 : (heightSize >= INT_MIN)) (PreH17 : ((width * currentHeight) >= INT_MIN)) (PreH18 : (index > maximumIndex)) (PreH19 : (index >= minimumIndex)) (PreH20 : ((width * currentHeight) > maximumArea)) (PreH21 : (2 <= heightSize)) (PreH22 : (heightSize <= 100000)) (PreH23 : (((@Zlength Int) (l)) = heightSize)) (PreH24 : (1 <= k)) (PreH25 : (k < heightSize)) (PreH26 : (index = (Znth k sorted_i (0 : Int)))) (PreH27 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH28 : (currentHeight = (Znth index l (0 : Int)))) (PreH29 : ((0 : Int) <= index)) (PreH30 : (index < heightSize)) (PreH31 : ((0 : Int) <= minimumIndex)) (PreH32 : (minimumIndex <= maximumIndex)) (PreH33 : (maximumIndex < heightSize)) (PreH34 : ((0 : Int) <= currentHeight)) (PreH35 : (currentHeight <= 10000)) (PreH36 : ((0 : Int) <= distanceToMinimum)) (PreH37 : (distanceToMinimum <= 99999)) (PreH38 : ((0 : Int) <= distanceToMaximum)) (PreH39 : (distanceToMaximum <= 99999)) (PreH40 : (distanceToMinimum = (index - minimumIndex))) (PreH41 : (distanceToMaximum = (index - maximumIndex))) (PreH42 : (distanceToMinimum <= width)) (PreH43 : (distanceToMaximum <= width)) (PreH44 : (width = distanceToMinimum)) (PreH45 : ((0 : Int) <= width)) (PreH46 : (width <= 99999)) (PreH47 : ((0 : Int) <= maximumArea)) (PreH48 : (maximumArea <= 999990000)) (PreH49 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH50 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH51 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (index))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_safety_wit_59 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (distanceToMinimum = distanceToMinimum)) (PreH2 : (maximumArea <= INT_MAX)) (PreH3 : (distanceToMaximum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight) <= INT_MAX)) (PreH11 : (maximumArea >= INT_MIN)) (PreH12 : (distanceToMaximum >= INT_MIN)) (PreH13 : (maximumIndex >= INT_MIN)) (PreH14 : (minimumIndex >= INT_MIN)) (PreH15 : (currentHeight >= INT_MIN)) (PreH16 : (index >= INT_MIN)) (PreH17 : (k >= INT_MIN)) (PreH18 : (heightSize >= INT_MIN)) (PreH19 : ((width * currentHeight) >= INT_MIN)) (PreH20 : (index > maximumIndex)) (PreH21 : (index >= minimumIndex)) (PreH22 : ((width * currentHeight) <= maximumArea)) (PreH23 : (2 <= heightSize)) (PreH24 : (heightSize <= 100000)) (PreH25 : (((@Zlength Int) (l)) = heightSize)) (PreH26 : (1 <= k)) (PreH27 : (k < heightSize)) (PreH28 : (index = (Znth k sorted_i (0 : Int)))) (PreH29 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH30 : (currentHeight = (Znth index l (0 : Int)))) (PreH31 : ((0 : Int) <= index)) (PreH32 : (index < heightSize)) (PreH33 : ((0 : Int) <= minimumIndex)) (PreH34 : (minimumIndex <= maximumIndex)) (PreH35 : (maximumIndex < heightSize)) (PreH36 : ((0 : Int) <= currentHeight)) (PreH37 : (currentHeight <= 10000)) (PreH38 : ((0 : Int) <= distanceToMinimum)) (PreH39 : (distanceToMinimum <= 99999)) (PreH40 : ((0 : Int) <= distanceToMaximum)) (PreH41 : (distanceToMaximum <= 99999)) (PreH42 : (distanceToMinimum = (index - minimumIndex))) (PreH43 : (distanceToMaximum = (index - maximumIndex))) (PreH44 : (distanceToMinimum <= width)) (PreH45 : (distanceToMaximum <= width)) (PreH46 : (width = distanceToMaximum)) (PreH47 : ((0 : Int) <= width)) (PreH48 : (width <= 99999)) (PreH49 : ((0 : Int) <= maximumArea)) (PreH50 : (maximumArea <= 999990000)) (PreH51 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH52 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH53 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (index))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_safety_wit_60 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (distanceToMinimum = distanceToMinimum)) (PreH2 : (maximumArea <= INT_MAX)) (PreH3 : (distanceToMaximum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight) <= INT_MAX)) (PreH11 : (maximumArea >= INT_MIN)) (PreH12 : (distanceToMaximum >= INT_MIN)) (PreH13 : (maximumIndex >= INT_MIN)) (PreH14 : (minimumIndex >= INT_MIN)) (PreH15 : (currentHeight >= INT_MIN)) (PreH16 : (index >= INT_MIN)) (PreH17 : (k >= INT_MIN)) (PreH18 : (heightSize >= INT_MIN)) (PreH19 : ((width * currentHeight) >= INT_MIN)) (PreH20 : (index > maximumIndex)) (PreH21 : (index >= minimumIndex)) (PreH22 : ((width * currentHeight) <= maximumArea)) (PreH23 : (2 <= heightSize)) (PreH24 : (heightSize <= 100000)) (PreH25 : (((@Zlength Int) (l)) = heightSize)) (PreH26 : (1 <= k)) (PreH27 : (k < heightSize)) (PreH28 : (index = (Znth k sorted_i (0 : Int)))) (PreH29 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH30 : (currentHeight = (Znth index l (0 : Int)))) (PreH31 : ((0 : Int) <= index)) (PreH32 : (index < heightSize)) (PreH33 : ((0 : Int) <= minimumIndex)) (PreH34 : (minimumIndex <= maximumIndex)) (PreH35 : (maximumIndex < heightSize)) (PreH36 : ((0 : Int) <= currentHeight)) (PreH37 : (currentHeight <= 10000)) (PreH38 : ((0 : Int) <= distanceToMinimum)) (PreH39 : (distanceToMinimum <= 99999)) (PreH40 : ((0 : Int) <= distanceToMaximum)) (PreH41 : (distanceToMaximum <= 99999)) (PreH42 : (distanceToMinimum = (index - minimumIndex))) (PreH43 : (distanceToMaximum = (index - maximumIndex))) (PreH44 : (distanceToMinimum <= width)) (PreH45 : (distanceToMaximum <= width)) (PreH46 : (width = distanceToMinimum)) (PreH47 : ((0 : Int) <= width)) (PreH48 : (width <= 99999)) (PreH49 : ((0 : Int) <= maximumArea)) (PreH50 : (maximumArea <= 999990000)) (PreH51 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH52 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH53 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (index))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_safety_wit_61 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMaximum = distanceToMaximum)) (PreH3 : (distanceToMinimum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight) <= INT_MAX)) (PreH11 : (distanceToMinimum >= INT_MIN)) (PreH12 : (maximumIndex >= INT_MIN)) (PreH13 : (minimumIndex >= INT_MIN)) (PreH14 : (currentHeight >= INT_MIN)) (PreH15 : (index >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (heightSize >= INT_MIN)) (PreH18 : ((width * currentHeight) >= INT_MIN)) (PreH19 : (index < minimumIndex)) (PreH20 : ((width * currentHeight) > maximumArea)) (PreH21 : (2 <= heightSize)) (PreH22 : (heightSize <= 100000)) (PreH23 : (((@Zlength Int) (l)) = heightSize)) (PreH24 : (1 <= k)) (PreH25 : (k < heightSize)) (PreH26 : (index = (Znth k sorted_i (0 : Int)))) (PreH27 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH28 : (currentHeight = (Znth index l (0 : Int)))) (PreH29 : ((0 : Int) <= index)) (PreH30 : (index < heightSize)) (PreH31 : ((0 : Int) <= minimumIndex)) (PreH32 : (minimumIndex <= maximumIndex)) (PreH33 : (maximumIndex < heightSize)) (PreH34 : ((0 : Int) <= currentHeight)) (PreH35 : (currentHeight <= 10000)) (PreH36 : ((0 : Int) <= distanceToMinimum)) (PreH37 : (distanceToMinimum <= 99999)) (PreH38 : ((0 : Int) <= distanceToMaximum)) (PreH39 : (distanceToMaximum <= 99999)) (PreH40 : (distanceToMinimum = (minimumIndex - index))) (PreH41 : (distanceToMaximum = (maximumIndex - index))) (PreH42 : (distanceToMinimum <= width)) (PreH43 : (distanceToMaximum <= width)) (PreH44 : (width = distanceToMaximum)) (PreH45 : ((0 : Int) <= width)) (PreH46 : (width <= 99999)) (PreH47 : ((0 : Int) <= maximumArea)) (PreH48 : (maximumArea <= 999990000)) (PreH49 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH50 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH51 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (index))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_safety_wit_62 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMaximum = distanceToMaximum)) (PreH3 : (distanceToMinimum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight) <= INT_MAX)) (PreH11 : (distanceToMinimum >= INT_MIN)) (PreH12 : (maximumIndex >= INT_MIN)) (PreH13 : (minimumIndex >= INT_MIN)) (PreH14 : (currentHeight >= INT_MIN)) (PreH15 : (index >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (heightSize >= INT_MIN)) (PreH18 : ((width * currentHeight) >= INT_MIN)) (PreH19 : (index < minimumIndex)) (PreH20 : ((width * currentHeight) > maximumArea)) (PreH21 : (2 <= heightSize)) (PreH22 : (heightSize <= 100000)) (PreH23 : (((@Zlength Int) (l)) = heightSize)) (PreH24 : (1 <= k)) (PreH25 : (k < heightSize)) (PreH26 : (index = (Znth k sorted_i (0 : Int)))) (PreH27 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH28 : (currentHeight = (Znth index l (0 : Int)))) (PreH29 : ((0 : Int) <= index)) (PreH30 : (index < heightSize)) (PreH31 : ((0 : Int) <= minimumIndex)) (PreH32 : (minimumIndex <= maximumIndex)) (PreH33 : (maximumIndex < heightSize)) (PreH34 : ((0 : Int) <= currentHeight)) (PreH35 : (currentHeight <= 10000)) (PreH36 : ((0 : Int) <= distanceToMinimum)) (PreH37 : (distanceToMinimum <= 99999)) (PreH38 : ((0 : Int) <= distanceToMaximum)) (PreH39 : (distanceToMaximum <= 99999)) (PreH40 : (distanceToMinimum = (minimumIndex - index))) (PreH41 : (distanceToMaximum = (maximumIndex - index))) (PreH42 : (distanceToMinimum <= width)) (PreH43 : (distanceToMaximum <= width)) (PreH44 : (width = distanceToMinimum)) (PreH45 : ((0 : Int) <= width)) (PreH46 : (width <= 99999)) (PreH47 : ((0 : Int) <= maximumArea)) (PreH48 : (maximumArea <= 999990000)) (PreH49 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH50 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH51 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (index))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_safety_wit_63 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMaximum = distanceToMaximum)) (PreH3 : (maximumArea <= INT_MAX)) (PreH4 : (distanceToMinimum <= INT_MAX)) (PreH5 : (maximumIndex <= INT_MAX)) (PreH6 : (minimumIndex <= INT_MAX)) (PreH7 : (currentHeight <= INT_MAX)) (PreH8 : (index <= INT_MAX)) (PreH9 : (k <= INT_MAX)) (PreH10 : (heightSize <= INT_MAX)) (PreH11 : ((width * currentHeight) <= INT_MAX)) (PreH12 : (maximumArea >= INT_MIN)) (PreH13 : (distanceToMinimum >= INT_MIN)) (PreH14 : (maximumIndex >= INT_MIN)) (PreH15 : (minimumIndex >= INT_MIN)) (PreH16 : (currentHeight >= INT_MIN)) (PreH17 : (index >= INT_MIN)) (PreH18 : (k >= INT_MIN)) (PreH19 : (heightSize >= INT_MIN)) (PreH20 : ((width * currentHeight) >= INT_MIN)) (PreH21 : (index < minimumIndex)) (PreH22 : ((width * currentHeight) <= maximumArea)) (PreH23 : (2 <= heightSize)) (PreH24 : (heightSize <= 100000)) (PreH25 : (((@Zlength Int) (l)) = heightSize)) (PreH26 : (1 <= k)) (PreH27 : (k < heightSize)) (PreH28 : (index = (Znth k sorted_i (0 : Int)))) (PreH29 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH30 : (currentHeight = (Znth index l (0 : Int)))) (PreH31 : ((0 : Int) <= index)) (PreH32 : (index < heightSize)) (PreH33 : ((0 : Int) <= minimumIndex)) (PreH34 : (minimumIndex <= maximumIndex)) (PreH35 : (maximumIndex < heightSize)) (PreH36 : ((0 : Int) <= currentHeight)) (PreH37 : (currentHeight <= 10000)) (PreH38 : ((0 : Int) <= distanceToMinimum)) (PreH39 : (distanceToMinimum <= 99999)) (PreH40 : ((0 : Int) <= distanceToMaximum)) (PreH41 : (distanceToMaximum <= 99999)) (PreH42 : (distanceToMinimum = (minimumIndex - index))) (PreH43 : (distanceToMaximum = (maximumIndex - index))) (PreH44 : (distanceToMinimum <= width)) (PreH45 : (distanceToMaximum <= width)) (PreH46 : (width = distanceToMaximum)) (PreH47 : ((0 : Int) <= width)) (PreH48 : (width <= 99999)) (PreH49 : ((0 : Int) <= maximumArea)) (PreH50 : (maximumArea <= 999990000)) (PreH51 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH52 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH53 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (index))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_safety_wit_64 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMaximum = distanceToMaximum)) (PreH3 : (maximumArea <= INT_MAX)) (PreH4 : (distanceToMinimum <= INT_MAX)) (PreH5 : (maximumIndex <= INT_MAX)) (PreH6 : (minimumIndex <= INT_MAX)) (PreH7 : (currentHeight <= INT_MAX)) (PreH8 : (index <= INT_MAX)) (PreH9 : (k <= INT_MAX)) (PreH10 : (heightSize <= INT_MAX)) (PreH11 : ((width * currentHeight) <= INT_MAX)) (PreH12 : (maximumArea >= INT_MIN)) (PreH13 : (distanceToMinimum >= INT_MIN)) (PreH14 : (maximumIndex >= INT_MIN)) (PreH15 : (minimumIndex >= INT_MIN)) (PreH16 : (currentHeight >= INT_MIN)) (PreH17 : (index >= INT_MIN)) (PreH18 : (k >= INT_MIN)) (PreH19 : (heightSize >= INT_MIN)) (PreH20 : ((width * currentHeight) >= INT_MIN)) (PreH21 : (index < minimumIndex)) (PreH22 : ((width * currentHeight) <= maximumArea)) (PreH23 : (2 <= heightSize)) (PreH24 : (heightSize <= 100000)) (PreH25 : (((@Zlength Int) (l)) = heightSize)) (PreH26 : (1 <= k)) (PreH27 : (k < heightSize)) (PreH28 : (index = (Znth k sorted_i (0 : Int)))) (PreH29 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH30 : (currentHeight = (Znth index l (0 : Int)))) (PreH31 : ((0 : Int) <= index)) (PreH32 : (index < heightSize)) (PreH33 : ((0 : Int) <= minimumIndex)) (PreH34 : (minimumIndex <= maximumIndex)) (PreH35 : (maximumIndex < heightSize)) (PreH36 : ((0 : Int) <= currentHeight)) (PreH37 : (currentHeight <= 10000)) (PreH38 : ((0 : Int) <= distanceToMinimum)) (PreH39 : (distanceToMinimum <= 99999)) (PreH40 : ((0 : Int) <= distanceToMaximum)) (PreH41 : (distanceToMaximum <= 99999)) (PreH42 : (distanceToMinimum = (minimumIndex - index))) (PreH43 : (distanceToMaximum = (maximumIndex - index))) (PreH44 : (distanceToMinimum <= width)) (PreH45 : (distanceToMaximum <= width)) (PreH46 : (width = distanceToMinimum)) (PreH47 : ((0 : Int) <= width)) (PreH48 : (width <= 99999)) (PreH49 : ((0 : Int) <= maximumArea)) (PreH50 : (maximumArea <= 999990000)) (PreH51 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH52 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH53 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (index))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_safety_wit_65 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_safety_wit_66 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_safety_wit_67 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_safety_wit_68 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_safety_wit_69 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_safety_wit_70 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_safety_wit_71 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_safety_wit_72 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_safety_wit_73 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_safety_wit_74 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_safety_wit_75 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_safety_wit_76 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_safety_wit_77 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_safety_wit_78 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_safety_wit_79 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_safety_wit_80 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def maxAreaNLogN_entail_wit_1 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.undef_full ( &( "bufferIndex" ) ) 100000)
  ** (intArray.undef_full ( &( "bufferHeight" ) ) 100000)
  ** (intArray.undef_full ( &( "workIndex" ) ) 100000)
  ** (intArray.undef_full ( &( "workHeight" ) ) 100000)
  ** (intArray.full height heightSize l)
|--
  EX work_h : (List Int), EX work_i : (List Int), EX buffer_h : (List Int), EX buffer_i : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= heightSize) ” &&
  “ (((@Zlength Int) (work_h)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (work_i)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (buffer_h)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (buffer_i)) = (0 : Int)) ” &&
  “ (WorkspacePrefixNLogN l work_h work_i (0 : Int)) ” &&
  “ (WorkspacePrefixNLogN l buffer_h buffer_i (0 : Int)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) (0 : Int) work_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) (0 : Int) heightSize)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) (0 : Int) work_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) (0 : Int) heightSize)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) (0 : Int) buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) (0 : Int) heightSize)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) (0 : Int) buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) (0 : Int) heightSize)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.undef_full ( &( "bufferIndex" ) ) 100000)
  ** (intArray.undef_full ( &( "bufferHeight" ) ) 100000)
  ** (intArray.undef_full ( &( "workIndex" ) ) 100000)
  ** (intArray.undef_full ( &( "workHeight" ) ) 100000)
|--
  “ (WorkspacePrefixNLogN l (@List.nil Int) (@List.nil Int) (0 : Int)) ” &&
  “ (WorkspacePrefixNLogN l (@List.nil Int) (@List.nil Int) (0 : Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  (intArray.undef_seg ( &( "workHeight" ) ) (0 : Int) heightSize)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) (0 : Int) heightSize)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) (0 : Int) heightSize)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) (0 : Int) heightSize)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
)

noncomputable def maxAreaNLogN_entail_wit_1_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.undef_full ( &( "bufferIndex" ) ) 100000)
  ** (intArray.undef_full ( &( "bufferHeight" ) ) 100000)
  ** (intArray.undef_full ( &( "workIndex" ) ) 100000)
  ** (intArray.undef_full ( &( "workHeight" ) ) 100000)
|--
  “ (WorkspacePrefixNLogN l (@List.nil Int) (@List.nil Int) (0 : Int)) ”

noncomputable def maxAreaNLogN_entail_wit_1_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.undef_full ( &( "bufferIndex" ) ) 100000)
  ** (intArray.undef_full ( &( "bufferHeight" ) ) 100000)
  ** (intArray.undef_full ( &( "workIndex" ) ) 100000)
  ** (intArray.undef_full ( &( "workHeight" ) ) 100000)
|--
  “ (WorkspacePrefixNLogN l (@List.nil Int) (@List.nil Int) (0 : Int)) ”

noncomputable def maxAreaNLogN_entail_wit_1_split_goal_3 : Prop :=
  forall (l : (List Int)) (heightSize : Int) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.undef_full ( &( "bufferIndex" ) ) 100000)
  ** (intArray.undef_full ( &( "bufferHeight" ) ) 100000)
  ** (intArray.undef_full ( &( "workIndex" ) ) 100000)
  ** (intArray.undef_full ( &( "workHeight" ) ) 100000)
|--
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”

noncomputable def maxAreaNLogN_entail_wit_1_split_goal_4 : Prop :=
  forall (l : (List Int)) (heightSize : Int) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.undef_full ( &( "bufferIndex" ) ) 100000)
  ** (intArray.undef_full ( &( "bufferHeight" ) ) 100000)
  ** (intArray.undef_full ( &( "workIndex" ) ) 100000)
  ** (intArray.undef_full ( &( "workHeight" ) ) 100000)
|--
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”

noncomputable def maxAreaNLogN_entail_wit_1_split_goal_5 : Prop :=
  forall (l : (List Int)) (heightSize : Int) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.undef_full ( &( "bufferIndex" ) ) 100000)
  ** (intArray.undef_full ( &( "bufferHeight" ) ) 100000)
  ** (intArray.undef_full ( &( "workIndex" ) ) 100000)
  ** (intArray.undef_full ( &( "workHeight" ) ) 100000)
|--
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”

noncomputable def maxAreaNLogN_entail_wit_1_split_goal_6 : Prop :=
  forall (l : (List Int)) (heightSize : Int) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.undef_full ( &( "bufferIndex" ) ) 100000)
  ** (intArray.undef_full ( &( "bufferHeight" ) ) 100000)
  ** (intArray.undef_full ( &( "workIndex" ) ) 100000)
  ** (intArray.undef_full ( &( "workHeight" ) ) 100000)
|--
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”

noncomputable def maxAreaNLogN_entail_wit_1_split_goal_spatial : Prop :=
  forall (l : (List Int)) (heightSize : Int) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.undef_full ( &( "bufferIndex" ) ) 100000)
  ** (intArray.undef_full ( &( "bufferHeight" ) ) 100000)
  ** (intArray.undef_full ( &( "workIndex" ) ) 100000)
  ** (intArray.undef_full ( &( "workHeight" ) ) 100000)
|--
  (intArray.undef_seg ( &( "workHeight" ) ) (0 : Int) heightSize)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) (0 : Int) heightSize)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) (0 : Int) heightSize)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) (0 : Int) heightSize)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)

noncomputable def maxAreaNLogN_entail_wit_2 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Int) (work_h)) = k)) (PreH8 : (((@Zlength Int) (work_i)) = k)) (PreH9 : (((@Zlength Int) (buffer_h)) = k)) (PreH10 : (((@Zlength Int) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k)) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full ( &( "bufferIndex" ) ) (k + 1) (buffer_i ++ (k :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) (k + 1) heightSize)
  ** (intArray.full ( &( "bufferHeight" ) ) (k + 1) (buffer_h ++ ((Znth k l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) (k + 1) heightSize)
  ** (intArray.full ( &( "workIndex" ) ) (k + 1) (work_i ++ (k :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "workIndex" ) ) (k + 1) heightSize)
  ** (intArray.full ( &( "workHeight" ) ) (k + 1) (work_h ++ ((Znth k l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "workHeight" ) ) (k + 1) heightSize)
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX work_h_2 : (List Int), EX work_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ ((0 : Int) <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ (((@Zlength Int) (work_h_2)) = (k + 1)) ” &&
  “ (((@Zlength Int) (work_i_2)) = (k + 1)) ” &&
  “ (((@Zlength Int) (buffer_h_2)) = (k + 1)) ” &&
  “ (((@Zlength Int) (buffer_i_2)) = (k + 1)) ” &&
  “ (WorkspacePrefixNLogN l work_h_2 work_i_2 (k + 1)) ” &&
  “ (WorkspacePrefixNLogN l buffer_h_2 buffer_i_2 (k + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) (k + 1) work_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) (k + 1) heightSize)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) (k + 1) work_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) (k + 1) heightSize)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) (k + 1) buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) (k + 1) heightSize)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) (k + 1) buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) (k + 1) heightSize)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Int) (work_h)) = k)) (PreH8 : (((@Zlength Int) (work_i)) = k)) (PreH9 : (((@Zlength Int) (buffer_h)) = k)) (PreH10 : (((@Zlength Int) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k)) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (WorkspacePrefixNLogN l (buffer_h ++ ((Znth k l (0 : Int)) :: (@List.nil Int))) (buffer_i ++ (k :: (@List.nil Int))) (k + 1)) ” &&
  “ (WorkspacePrefixNLogN l (work_h ++ ((Znth k l (0 : Int)) :: (@List.nil Int))) (work_i ++ (k :: (@List.nil Int))) (k + 1)) ” &&
  “ (((@Zlength Int) ((buffer_i ++ (k :: (@List.nil Int))))) = (k + 1)) ” &&
  “ (((@Zlength Int) ((buffer_h ++ ((Znth k l (0 : Int)) :: (@List.nil Int))))) = (k + 1)) ” &&
  “ (((@Zlength Int) ((work_i ++ (k :: (@List.nil Int))))) = (k + 1)) ” &&
  “ (((@Zlength Int) ((work_h ++ ((Znth k l (0 : Int)) :: (@List.nil Int))))) = (k + 1)) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_2_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Int) (work_h)) = k)) (PreH8 : (((@Zlength Int) (work_i)) = k)) (PreH9 : (((@Zlength Int) (buffer_h)) = k)) (PreH10 : (((@Zlength Int) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k)) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (WorkspacePrefixNLogN l (buffer_h ++ ((Znth k l (0 : Int)) :: (@List.nil Int))) (buffer_i ++ (k :: (@List.nil Int))) (k + 1))

noncomputable def maxAreaNLogN_entail_wit_2_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Int) (work_h)) = k)) (PreH8 : (((@Zlength Int) (work_i)) = k)) (PreH9 : (((@Zlength Int) (buffer_h)) = k)) (PreH10 : (((@Zlength Int) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k)) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (WorkspacePrefixNLogN l (work_h ++ ((Znth k l (0 : Int)) :: (@List.nil Int))) (work_i ++ (k :: (@List.nil Int))) (k + 1))

noncomputable def maxAreaNLogN_entail_wit_2_split_goal_3 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Int) (work_h)) = k)) (PreH8 : (((@Zlength Int) (work_i)) = k)) (PreH9 : (((@Zlength Int) (buffer_h)) = k)) (PreH10 : (((@Zlength Int) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k)) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (((@Zlength Int) ((buffer_i ++ (k :: (@List.nil Int))))) = (k + 1))

noncomputable def maxAreaNLogN_entail_wit_2_split_goal_4 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Int) (work_h)) = k)) (PreH8 : (((@Zlength Int) (work_i)) = k)) (PreH9 : (((@Zlength Int) (buffer_h)) = k)) (PreH10 : (((@Zlength Int) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k)) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (((@Zlength Int) ((buffer_h ++ ((Znth k l (0 : Int)) :: (@List.nil Int))))) = (k + 1))

noncomputable def maxAreaNLogN_entail_wit_2_split_goal_5 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Int) (work_h)) = k)) (PreH8 : (((@Zlength Int) (work_i)) = k)) (PreH9 : (((@Zlength Int) (buffer_h)) = k)) (PreH10 : (((@Zlength Int) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k)) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (((@Zlength Int) ((work_i ++ (k :: (@List.nil Int))))) = (k + 1))

noncomputable def maxAreaNLogN_entail_wit_2_split_goal_6 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Int) (work_h)) = k)) (PreH8 : (((@Zlength Int) (work_i)) = k)) (PreH9 : (((@Zlength Int) (buffer_h)) = k)) (PreH10 : (((@Zlength Int) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k)) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (((@Zlength Int) ((work_h ++ ((Znth k l (0 : Int)) :: (@List.nil Int))))) = (k + 1))

noncomputable def maxAreaNLogN_entail_wit_3 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) ,
forall (PreH1 : (k >= heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Int) (work_h)) = k)) (PreH8 : (((@Zlength Int) (work_i)) = k)) (PreH9 : (((@Zlength Int) (buffer_h)) = k)) (PreH10 : (((@Zlength Int) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k)) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) k work_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) k work_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) k buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) k buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX work0_h : (List Int), EX work0_i : (List Int), EX buffer0_h : (List Int), EX buffer0_i : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (((@Zlength Int) (work0_h)) = heightSize) ” &&
  “ (((@Zlength Int) (work0_i)) = heightSize) ” &&
  “ (((@Zlength Int) (buffer0_h)) = heightSize) ” &&
  “ (((@Zlength Int) (buffer0_i)) = heightSize) ” &&
  “ (WorkspacePrefixNLogN l work0_h work0_i heightSize) ” &&
  “ (WorkspacePrefixNLogN l buffer0_h buffer0_i heightSize) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full (( &( "workHeight" ) ) + ((0 : Int) * sizeof(INT))) heightSize work0_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full (( &( "workIndex" ) ) + ((0 : Int) * sizeof(INT))) heightSize work0_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full (( &( "bufferHeight" ) ) + ((0 : Int) * sizeof(INT))) heightSize buffer0_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full (( &( "bufferIndex" ) ) + ((0 : Int) * sizeof(INT))) heightSize buffer0_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) ,
forall (PreH1 : (k >= heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Int) (work_h)) = k)) (PreH8 : (((@Zlength Int) (work_i)) = k)) (PreH9 : (((@Zlength Int) (buffer_h)) = k)) (PreH10 : (((@Zlength Int) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k)) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full ( &( "workHeight" ) ) k work_h)
  ** (intArray.full ( &( "workIndex" ) ) k work_i)
  ** (intArray.full ( &( "bufferHeight" ) ) k buffer_h)
  ** (intArray.full ( &( "bufferIndex" ) ) k buffer_i)
|--
  EX work0_h : (List Int), EX work0_i : (List Int), EX buffer0_h : (List Int), EX buffer0_i : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (((@Zlength Int) (work0_h)) = heightSize) ” &&
  “ (((@Zlength Int) (work0_i)) = heightSize) ” &&
  “ (((@Zlength Int) (buffer0_h)) = heightSize) ” &&
  “ (((@Zlength Int) (buffer0_i)) = heightSize) ” &&
  “ (WorkspacePrefixNLogN l work0_h work0_i heightSize) ” &&
  “ (WorkspacePrefixNLogN l buffer0_h buffer0_i heightSize) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full (( &( "workHeight" ) ) + ((0 : Int) * sizeof(INT))) heightSize work0_h)
  ** (intArray.full (( &( "workIndex" ) ) + ((0 : Int) * sizeof(INT))) heightSize work0_i)
  ** (intArray.full (( &( "bufferHeight" ) ) + ((0 : Int) * sizeof(INT))) heightSize buffer0_h)
  ** (intArray.full (( &( "bufferIndex" ) ) + ((0 : Int) * sizeof(INT))) heightSize buffer0_i)
)

noncomputable def maxAreaNLogN_entail_wit_4 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i (0 : Int) heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : (((@Zlength Int) (work0_h)) = heightSize)) (PreH6 : (((@Zlength Int) (work0_i)) = heightSize)) (PreH7 : (((@Zlength Int) (buffer0_h)) = heightSize)) (PreH8 : (((@Zlength Int) (buffer0_i)) = heightSize)) (PreH9 : (WorkspacePrefixNLogN l work0_h work0_i heightSize)) (PreH10 : (WorkspacePrefixNLogN l buffer0_h buffer0_i heightSize)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full (( &( "workHeight" ) ) + ((0 : Int) * sizeof(INT))) heightSize work_h)
  ** (intArray.full (( &( "workIndex" ) ) + ((0 : Int) * sizeof(INT))) heightSize work_i)
  ** (intArray.full (( &( "bufferHeight" ) ) + ((0 : Int) * sizeof(INT))) heightSize buffer_h)
  ** (intArray.full (( &( "bufferIndex" ) ) + ((0 : Int) * sizeof(INT))) heightSize buffer_i)
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h : (List Int), EX sorted_i : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i (0 : Int) heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : (((@Zlength Int) (work0_h)) = heightSize)) (PreH6 : (((@Zlength Int) (work0_i)) = heightSize)) (PreH7 : (((@Zlength Int) (buffer0_h)) = heightSize)) (PreH8 : (((@Zlength Int) (buffer0_i)) = heightSize)) (PreH9 : (WorkspacePrefixNLogN l work0_h work0_i heightSize)) (PreH10 : (WorkspacePrefixNLogN l buffer0_h buffer0_i heightSize)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full (( &( "workHeight" ) ) + ((0 : Int) * sizeof(INT))) heightSize work_h)
  ** (intArray.full (( &( "workIndex" ) ) + ((0 : Int) * sizeof(INT))) heightSize work_i)
  ** (intArray.full (( &( "bufferHeight" ) ) + ((0 : Int) * sizeof(INT))) heightSize buffer_h)
  ** (intArray.full (( &( "bufferIndex" ) ) + ((0 : Int) * sizeof(INT))) heightSize buffer_i)
|--
  EX sorted_h : (List Int), EX sorted_i : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
)

noncomputable def maxAreaNLogN_entail_wit_5 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= heightSize) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) sorted_i (0 : Int))) ” &&
  “ ((Znth (0 : Int) sorted_i (0 : Int)) <= (Znth (0 : Int) sorted_i (0 : Int))) ” &&
  “ ((Znth (0 : Int) sorted_i (0 : Int)) < heightSize) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 1 (Znth (0 : Int) sorted_i (0 : Int)) (Znth (0 : Int) sorted_i (0 : Int))) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 1 (0 : Int)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i 1 (0 : Int)) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i 1 (Znth (0 : Int) sorted_i (0 : Int)) (Znth (0 : Int) sorted_i (0 : Int))) ” &&
  “ ((Znth (0 : Int) sorted_i (0 : Int)) < heightSize) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) sorted_i (0 : Int))) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_5_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i 1 (0 : Int))

noncomputable def maxAreaNLogN_entail_wit_5_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i 1 (Znth (0 : Int) sorted_i (0 : Int)) (Znth (0 : Int) sorted_i (0 : Int)))

noncomputable def maxAreaNLogN_entail_wit_5_split_goal_3 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((Znth (0 : Int) sorted_i (0 : Int)) < heightSize)

noncomputable def maxAreaNLogN_entail_wit_5_split_goal_4 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((0 : Int) <= (Znth (0 : Int) sorted_i (0 : Int)))

noncomputable def maxAreaNLogN_entail_wit_6_1 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (((Znth k sorted_i (0 : Int)) - minimumIndex) > (-(maximumIndex - (Znth k sorted_i (0 : Int)))))) (PreH2 : ((maximumIndex - (Znth k sorted_i (0 : Int))) < (0 : Int))) (PreH3 : (((Znth k sorted_i (0 : Int)) - minimumIndex) >= (0 : Int))) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Int) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : ((0 : Int) <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : ((0 : Int) <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k < heightSize) ” &&
  “ ((Znth k sorted_i (0 : Int)) = (Znth k sorted_i_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth k sorted_h_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth (Znth k sorted_i (0 : Int)) l (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth k sorted_i (0 : Int))) ” &&
  “ ((Znth k sorted_i (0 : Int)) < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (Znth k sorted_h (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) <= 10000) ” &&
  “ ((0 : Int) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= 99999) ” &&
  “ ((0 : Int) <= (-(maximumIndex - (Znth k sorted_i (0 : Int))))) ” &&
  “ ((-(maximumIndex - (Znth k sorted_i (0 : Int)))) <= 99999) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) = ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ ((-(maximumIndex - (Znth k sorted_i (0 : Int)))) = ((Znth k sorted_i (0 : Int)) - maximumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ ((-(maximumIndex - (Znth k sorted_i (0 : Int)))) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) = ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ ((0 : Int) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= 99999) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (((Znth k sorted_i (0 : Int)) - minimumIndex) > (-(maximumIndex - (Znth k sorted_i (0 : Int)))))) (PreH2 : ((maximumIndex - (Znth k sorted_i (0 : Int))) < (0 : Int))) (PreH3 : (((Znth k sorted_i (0 : Int)) - minimumIndex) >= (0 : Int))) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Int) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : ((0 : Int) <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : ((0 : Int) <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= 99999) ” &&
  “ ((-(maximumIndex - (Znth k sorted_i (0 : Int)))) <= 99999) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= 99999) ” &&
  “ ((Znth k sorted_h (0 : Int)) <= 10000) ” &&
  “ ((0 : Int) <= (Znth k sorted_h (0 : Int))) ” &&
  “ ((Znth k sorted_i (0 : Int)) < heightSize) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth (Znth k sorted_i (0 : Int)) l (0 : Int))) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_6_1_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (((Znth k sorted_i (0 : Int)) - minimumIndex) > (-(maximumIndex - (Znth k sorted_i (0 : Int)))))) (PreH2 : ((maximumIndex - (Znth k sorted_i (0 : Int))) < (0 : Int))) (PreH3 : (((Znth k sorted_i (0 : Int)) - minimumIndex) >= (0 : Int))) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Int) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : ((0 : Int) <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : ((0 : Int) <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (((Znth k sorted_i (0 : Int)) - minimumIndex) <= 99999)

noncomputable def maxAreaNLogN_entail_wit_6_1_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (((Znth k sorted_i (0 : Int)) - minimumIndex) > (-(maximumIndex - (Znth k sorted_i (0 : Int)))))) (PreH2 : ((maximumIndex - (Znth k sorted_i (0 : Int))) < (0 : Int))) (PreH3 : (((Znth k sorted_i (0 : Int)) - minimumIndex) >= (0 : Int))) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Int) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : ((0 : Int) <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : ((0 : Int) <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((-(maximumIndex - (Znth k sorted_i (0 : Int)))) <= 99999)

noncomputable def maxAreaNLogN_entail_wit_6_1_split_goal_3 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (((Znth k sorted_i (0 : Int)) - minimumIndex) > (-(maximumIndex - (Znth k sorted_i (0 : Int)))))) (PreH2 : ((maximumIndex - (Znth k sorted_i (0 : Int))) < (0 : Int))) (PreH3 : (((Znth k sorted_i (0 : Int)) - minimumIndex) >= (0 : Int))) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Int) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : ((0 : Int) <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : ((0 : Int) <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (((Znth k sorted_i (0 : Int)) - minimumIndex) <= 99999)

noncomputable def maxAreaNLogN_entail_wit_6_1_split_goal_4 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (((Znth k sorted_i (0 : Int)) - minimumIndex) > (-(maximumIndex - (Znth k sorted_i (0 : Int)))))) (PreH2 : ((maximumIndex - (Znth k sorted_i (0 : Int))) < (0 : Int))) (PreH3 : (((Znth k sorted_i (0 : Int)) - minimumIndex) >= (0 : Int))) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Int) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : ((0 : Int) <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : ((0 : Int) <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((Znth k sorted_h (0 : Int)) <= 10000)

noncomputable def maxAreaNLogN_entail_wit_6_1_split_goal_5 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (((Znth k sorted_i (0 : Int)) - minimumIndex) > (-(maximumIndex - (Znth k sorted_i (0 : Int)))))) (PreH2 : ((maximumIndex - (Znth k sorted_i (0 : Int))) < (0 : Int))) (PreH3 : (((Znth k sorted_i (0 : Int)) - minimumIndex) >= (0 : Int))) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Int) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : ((0 : Int) <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : ((0 : Int) <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((0 : Int) <= (Znth k sorted_h (0 : Int)))

noncomputable def maxAreaNLogN_entail_wit_6_1_split_goal_6 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (((Znth k sorted_i (0 : Int)) - minimumIndex) > (-(maximumIndex - (Znth k sorted_i (0 : Int)))))) (PreH2 : ((maximumIndex - (Znth k sorted_i (0 : Int))) < (0 : Int))) (PreH3 : (((Znth k sorted_i (0 : Int)) - minimumIndex) >= (0 : Int))) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Int) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : ((0 : Int) <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : ((0 : Int) <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((Znth k sorted_i (0 : Int)) < heightSize)

noncomputable def maxAreaNLogN_entail_wit_6_1_split_goal_7 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (((Znth k sorted_i (0 : Int)) - minimumIndex) > (-(maximumIndex - (Znth k sorted_i (0 : Int)))))) (PreH2 : ((maximumIndex - (Znth k sorted_i (0 : Int))) < (0 : Int))) (PreH3 : (((Znth k sorted_i (0 : Int)) - minimumIndex) >= (0 : Int))) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Int) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : ((0 : Int) <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : ((0 : Int) <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((Znth k sorted_h (0 : Int)) = (Znth (Znth k sorted_i (0 : Int)) l (0 : Int)))

noncomputable def maxAreaNLogN_entail_wit_6_2 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (((Znth k sorted_i (0 : Int)) - minimumIndex) > (maximumIndex - (Znth k sorted_i (0 : Int))))) (PreH2 : ((maximumIndex - (Znth k sorted_i (0 : Int))) >= (0 : Int))) (PreH3 : (((Znth k sorted_i (0 : Int)) - minimumIndex) >= (0 : Int))) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Int) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : ((0 : Int) <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : ((0 : Int) <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  (EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k < heightSize) ” &&
  “ ((Znth k sorted_i (0 : Int)) = (Znth k sorted_i_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth k sorted_h_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth (Znth k sorted_i (0 : Int)) l (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth k sorted_i (0 : Int))) ” &&
  “ ((Znth k sorted_i (0 : Int)) < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (Znth k sorted_h (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) <= 10000) ” &&
  “ ((0 : Int) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= 99999) ” &&
  “ ((0 : Int) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= 99999) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) = ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) = (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) = ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ ((0 : Int) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= 99999) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k < heightSize) ” &&
  “ ((Znth k sorted_i (0 : Int)) = (Znth k sorted_i_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth k sorted_h_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth (Znth k sorted_i (0 : Int)) l (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth k sorted_i (0 : Int))) ” &&
  “ ((Znth k sorted_i (0 : Int)) < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (Znth k sorted_h (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) <= 10000) ” &&
  “ ((0 : Int) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= 99999) ” &&
  “ ((0 : Int) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= 99999) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) = ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) = ((Znth k sorted_i (0 : Int)) - maximumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) = ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ ((0 : Int) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= 99999) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))

noncomputable def maxAreaNLogN_entail_wit_6_3 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (((Znth k sorted_i (0 : Int)) - minimumIndex) <= (-(maximumIndex - (Znth k sorted_i (0 : Int)))))) (PreH2 : ((maximumIndex - (Znth k sorted_i (0 : Int))) < (0 : Int))) (PreH3 : (((Znth k sorted_i (0 : Int)) - minimumIndex) >= (0 : Int))) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Int) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : ((0 : Int) <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : ((0 : Int) <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  (EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k < heightSize) ” &&
  “ ((Znth k sorted_i (0 : Int)) = (Znth k sorted_i_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth k sorted_h_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth (Znth k sorted_i (0 : Int)) l (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth k sorted_i (0 : Int))) ” &&
  “ ((Znth k sorted_i (0 : Int)) < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (Znth k sorted_h (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) <= 10000) ” &&
  “ ((0 : Int) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= 99999) ” &&
  “ ((0 : Int) <= (-(maximumIndex - (Znth k sorted_i (0 : Int))))) ” &&
  “ ((-(maximumIndex - (Znth k sorted_i (0 : Int)))) <= 99999) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) = ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ ((-(maximumIndex - (Znth k sorted_i (0 : Int)))) = ((Znth k sorted_i (0 : Int)) - maximumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= (-(maximumIndex - (Znth k sorted_i (0 : Int))))) ” &&
  “ ((-(maximumIndex - (Znth k sorted_i (0 : Int)))) <= (-(maximumIndex - (Znth k sorted_i (0 : Int))))) ” &&
  “ ((-(maximumIndex - (Znth k sorted_i (0 : Int)))) = (-(maximumIndex - (Znth k sorted_i (0 : Int))))) ” &&
  “ ((0 : Int) <= (-(maximumIndex - (Znth k sorted_i (0 : Int))))) ” &&
  “ ((-(maximumIndex - (Znth k sorted_i (0 : Int)))) <= 99999) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k < heightSize) ” &&
  “ ((Znth k sorted_i (0 : Int)) = (Znth k sorted_i_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth k sorted_h_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth (Znth k sorted_i (0 : Int)) l (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth k sorted_i (0 : Int))) ” &&
  “ ((Znth k sorted_i (0 : Int)) < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (Znth k sorted_h (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) <= 10000) ” &&
  “ ((0 : Int) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= 99999) ” &&
  “ ((0 : Int) <= (-(maximumIndex - (Znth k sorted_i (0 : Int))))) ” &&
  “ ((-(maximumIndex - (Znth k sorted_i (0 : Int)))) <= 99999) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) = ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ ((-(maximumIndex - (Znth k sorted_i (0 : Int)))) = ((Znth k sorted_i (0 : Int)) - maximumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= (-(maximumIndex - (Znth k sorted_i (0 : Int))))) ” &&
  “ ((-(maximumIndex - (Znth k sorted_i (0 : Int)))) <= (-(maximumIndex - (Znth k sorted_i (0 : Int))))) ” &&
  “ ((-(maximumIndex - (Znth k sorted_i (0 : Int)))) = ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ ((0 : Int) <= (-(maximumIndex - (Znth k sorted_i (0 : Int))))) ” &&
  “ ((-(maximumIndex - (Znth k sorted_i (0 : Int)))) <= 99999) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))

noncomputable def maxAreaNLogN_entail_wit_6_4 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : ((-((Znth k sorted_i (0 : Int)) - minimumIndex)) <= (maximumIndex - (Znth k sorted_i (0 : Int))))) (PreH2 : ((maximumIndex - (Znth k sorted_i (0 : Int))) >= (0 : Int))) (PreH3 : (((Znth k sorted_i (0 : Int)) - minimumIndex) < (0 : Int))) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Int) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : ((0 : Int) <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : ((0 : Int) <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  (EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k < heightSize) ” &&
  “ ((Znth k sorted_i (0 : Int)) = (Znth k sorted_i_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth k sorted_h_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth (Znth k sorted_i (0 : Int)) l (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth k sorted_i (0 : Int))) ” &&
  “ ((Znth k sorted_i (0 : Int)) < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (Znth k sorted_h (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) <= 10000) ” &&
  “ ((0 : Int) <= (-((Znth k sorted_i (0 : Int)) - minimumIndex))) ” &&
  “ ((-((Znth k sorted_i (0 : Int)) - minimumIndex)) <= 99999) ” &&
  “ ((0 : Int) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= 99999) ” &&
  “ ((-((Znth k sorted_i (0 : Int)) - minimumIndex)) = (minimumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) = (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((-((Znth k sorted_i (0 : Int)) - minimumIndex)) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) = (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((0 : Int) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= 99999) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k < heightSize) ” &&
  “ ((Znth k sorted_i (0 : Int)) = (Znth k sorted_i_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth k sorted_h_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth (Znth k sorted_i (0 : Int)) l (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth k sorted_i (0 : Int))) ” &&
  “ ((Znth k sorted_i (0 : Int)) < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (Znth k sorted_h (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) <= 10000) ” &&
  “ ((0 : Int) <= (-((Znth k sorted_i (0 : Int)) - minimumIndex))) ” &&
  “ ((-((Znth k sorted_i (0 : Int)) - minimumIndex)) <= 99999) ” &&
  “ ((0 : Int) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= 99999) ” &&
  “ ((-((Znth k sorted_i (0 : Int)) - minimumIndex)) = (minimumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) = (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((-((Znth k sorted_i (0 : Int)) - minimumIndex)) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) = (-((Znth k sorted_i (0 : Int)) - minimumIndex))) ” &&
  “ ((0 : Int) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= 99999) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))

noncomputable def maxAreaNLogN_entail_wit_6_5 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (((Znth k sorted_i (0 : Int)) - minimumIndex) <= (maximumIndex - (Znth k sorted_i (0 : Int))))) (PreH2 : ((maximumIndex - (Znth k sorted_i (0 : Int))) >= (0 : Int))) (PreH3 : (((Znth k sorted_i (0 : Int)) - minimumIndex) >= (0 : Int))) (PreH4 : (k < heightSize)) (PreH5 : (2 <= heightSize)) (PreH6 : (heightSize <= 100000)) (PreH7 : (((@Zlength Int) (l)) = heightSize)) (PreH8 : (1 <= k)) (PreH9 : (k <= heightSize)) (PreH10 : ((0 : Int) <= minimumIndex)) (PreH11 : (minimumIndex <= maximumIndex)) (PreH12 : (maximumIndex < heightSize)) (PreH13 : ((0 : Int) <= maximumArea)) (PreH14 : (maximumArea <= 999990000)) (PreH15 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH16 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH17 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  (EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k < heightSize) ” &&
  “ ((Znth k sorted_i (0 : Int)) = (Znth k sorted_i_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth k sorted_h_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth (Znth k sorted_i (0 : Int)) l (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth k sorted_i (0 : Int))) ” &&
  “ ((Znth k sorted_i (0 : Int)) < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (Znth k sorted_h (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) <= 10000) ” &&
  “ ((0 : Int) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= 99999) ” &&
  “ ((0 : Int) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= 99999) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) = (minimumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) = (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) = (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((0 : Int) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= 99999) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k < heightSize) ” &&
  “ ((Znth k sorted_i (0 : Int)) = (Znth k sorted_i_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth k sorted_h_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth (Znth k sorted_i (0 : Int)) l (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth k sorted_i (0 : Int))) ” &&
  “ ((Znth k sorted_i (0 : Int)) < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (Znth k sorted_h (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) <= 10000) ” &&
  “ ((0 : Int) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= 99999) ” &&
  “ ((0 : Int) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= 99999) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) = (minimumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) = (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) = ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ ((0 : Int) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= 99999) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k < heightSize) ” &&
  “ ((Znth k sorted_i (0 : Int)) = (Znth k sorted_i_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth k sorted_h_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth (Znth k sorted_i (0 : Int)) l (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth k sorted_i (0 : Int))) ” &&
  “ ((Znth k sorted_i (0 : Int)) < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (Znth k sorted_h (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) <= 10000) ” &&
  “ ((0 : Int) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= 99999) ” &&
  “ ((0 : Int) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= 99999) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) = (minimumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) = ((Znth k sorted_i (0 : Int)) - maximumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) = (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((0 : Int) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= 99999) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k < heightSize) ” &&
  “ ((Znth k sorted_i (0 : Int)) = (Znth k sorted_i_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth k sorted_h_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth (Znth k sorted_i (0 : Int)) l (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth k sorted_i (0 : Int))) ” &&
  “ ((Znth k sorted_i (0 : Int)) < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (Znth k sorted_h (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) <= 10000) ” &&
  “ ((0 : Int) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= 99999) ” &&
  “ ((0 : Int) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= 99999) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) = (minimumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) = ((Znth k sorted_i (0 : Int)) - maximumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) = ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ ((0 : Int) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= 99999) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k < heightSize) ” &&
  “ ((Znth k sorted_i (0 : Int)) = (Znth k sorted_i_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth k sorted_h_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth (Znth k sorted_i (0 : Int)) l (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth k sorted_i (0 : Int))) ” &&
  “ ((Znth k sorted_i (0 : Int)) < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (Znth k sorted_h (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) <= 10000) ” &&
  “ ((0 : Int) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= 99999) ” &&
  “ ((0 : Int) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= 99999) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) = ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) = (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) = (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((0 : Int) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= 99999) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k < heightSize) ” &&
  “ ((Znth k sorted_i (0 : Int)) = (Znth k sorted_i_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth k sorted_h_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth (Znth k sorted_i (0 : Int)) l (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth k sorted_i (0 : Int))) ” &&
  “ ((Znth k sorted_i (0 : Int)) < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (Znth k sorted_h (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) <= 10000) ” &&
  “ ((0 : Int) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= 99999) ” &&
  “ ((0 : Int) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= 99999) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) = ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) = (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) = ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ ((0 : Int) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= 99999) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k < heightSize) ” &&
  “ ((Znth k sorted_i (0 : Int)) = (Znth k sorted_i_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth k sorted_h_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth (Znth k sorted_i (0 : Int)) l (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth k sorted_i (0 : Int))) ” &&
  “ ((Znth k sorted_i (0 : Int)) < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (Znth k sorted_h (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) <= 10000) ” &&
  “ ((0 : Int) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= 99999) ” &&
  “ ((0 : Int) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= 99999) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) = ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) = ((Znth k sorted_i (0 : Int)) - maximumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) = (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((0 : Int) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= 99999) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k < heightSize) ” &&
  “ ((Znth k sorted_i (0 : Int)) = (Znth k sorted_i_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth k sorted_h_2 (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) = (Znth (Znth k sorted_i (0 : Int)) l (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth k sorted_i (0 : Int))) ” &&
  “ ((Znth k sorted_i (0 : Int)) < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (Znth k sorted_h (0 : Int))) ” &&
  “ ((Znth k sorted_h (0 : Int)) <= 10000) ” &&
  “ ((0 : Int) <= ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= 99999) ” &&
  “ ((0 : Int) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= 99999) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) = ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) = ((Znth k sorted_i (0 : Int)) - maximumIndex)) ” &&
  “ (((Znth k sorted_i (0 : Int)) - minimumIndex) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) = ((Znth k sorted_i (0 : Int)) - minimumIndex)) ” &&
  “ ((0 : Int) <= (maximumIndex - (Znth k sorted_i (0 : Int)))) ” &&
  “ ((maximumIndex - (Znth k sorted_i (0 : Int))) <= 99999) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))

noncomputable def maxAreaNLogN_entail_wit_7_1 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight) > maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i (0 : Int)))) (PreH9 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH10 : (currentHeight = (Znth index l (0 : Int)))) (PreH11 : ((0 : Int) <= index)) (PreH12 : (index < heightSize)) (PreH13 : ((0 : Int) <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : ((0 : Int) <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : ((0 : Int) <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : ((0 : Int) <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (minimumIndex - index))) (PreH23 : (distanceToMaximum = (maximumIndex - index))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMaximum)) (PreH27 : ((0 : Int) <= width)) (PreH28 : (width <= 99999)) (PreH29 : ((0 : Int) <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  (“ (distanceToMaximum = distanceToMaximum) ” &&
  “ (distanceToMinimum <= INT_MAX) ” &&
  “ (maximumIndex <= INT_MAX) ” &&
  “ (minimumIndex <= INT_MAX) ” &&
  “ (currentHeight <= INT_MAX) ” &&
  “ (index <= INT_MAX) ” &&
  “ (k <= INT_MAX) ” &&
  “ (heightSize <= INT_MAX) ” &&
  “ ((width * currentHeight) <= INT_MAX) ” &&
  “ (distanceToMinimum >= INT_MIN) ” &&
  “ (maximumIndex >= INT_MIN) ” &&
  “ (minimumIndex >= INT_MIN) ” &&
  “ (currentHeight >= INT_MIN) ” &&
  “ (index >= INT_MIN) ” &&
  “ (k >= INT_MIN) ” &&
  “ (heightSize >= INT_MIN) ” &&
  “ ((width * currentHeight) >= INT_MIN) ” &&
  “ (index < minimumIndex) ” &&
  “ ((width * currentHeight) > maximumArea) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k < heightSize) ” &&
  “ (index = (Znth k sorted_i (0 : Int))) ” &&
  “ (currentHeight = (Znth k sorted_h (0 : Int))) ” &&
  “ (currentHeight = (Znth index l (0 : Int))) ” &&
  “ ((0 : Int) <= index) ” &&
  “ (index < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= currentHeight) ” &&
  “ (currentHeight <= 10000) ” &&
  “ ((0 : Int) <= distanceToMinimum) ” &&
  “ (distanceToMinimum <= 99999) ” &&
  “ ((0 : Int) <= distanceToMaximum) ” &&
  “ (distanceToMaximum <= 99999) ” &&
  “ (distanceToMinimum = (minimumIndex - index)) ” &&
  “ (distanceToMaximum = (maximumIndex - index)) ” &&
  “ (distanceToMinimum <= width) ” &&
  “ (distanceToMaximum <= width) ” &&
  “ (width = distanceToMaximum) ” &&
  “ ((0 : Int) <= width) ” &&
  “ (width <= 99999) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (EX k_2 : Int, EX index_2 : Int, EX currentHeight_2 : Int, EX minimumIndex_2 : Int, EX maximumIndex_2 : Int, EX distanceToMinimum_2 : Int, EX distanceToMaximum_2 : Int, EX width_2 : Int, EX maximumArea_2 : Int,
  “ (distanceToMaximum_2 = distanceToMaximum_2) ” &&
  “ (distanceToMinimum_2 <= INT_MAX) ” &&
  “ (maximumIndex_2 <= INT_MAX) ” &&
  “ (minimumIndex_2 <= INT_MAX) ” &&
  “ (currentHeight_2 <= INT_MAX) ” &&
  “ (index_2 <= INT_MAX) ” &&
  “ (k_2 <= INT_MAX) ” &&
  “ (heightSize <= INT_MAX) ” &&
  “ ((width_2 * currentHeight_2) <= INT_MAX) ” &&
  “ (distanceToMinimum_2 >= INT_MIN) ” &&
  “ (maximumIndex_2 >= INT_MIN) ” &&
  “ (minimumIndex_2 >= INT_MIN) ” &&
  “ (currentHeight_2 >= INT_MIN) ” &&
  “ (index_2 >= INT_MIN) ” &&
  “ (k_2 >= INT_MIN) ” &&
  “ (heightSize >= INT_MIN) ” &&
  “ ((width_2 * currentHeight_2) >= INT_MIN) ” &&
  “ (index_2 < minimumIndex_2) ” &&
  “ ((width_2 * currentHeight_2) > maximumArea_2) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k_2) ” &&
  “ (k_2 < heightSize) ” &&
  “ (index_2 = (Znth k_2 sorted_i (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth k_2 sorted_h (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth index_2 l (0 : Int))) ” &&
  “ ((0 : Int) <= index_2) ” &&
  “ (index_2 < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex_2) ” &&
  “ (minimumIndex_2 <= maximumIndex_2) ” &&
  “ (maximumIndex_2 < heightSize) ” &&
  “ ((0 : Int) <= currentHeight_2) ” &&
  “ (currentHeight_2 <= 10000) ” &&
  “ ((0 : Int) <= distanceToMinimum_2) ” &&
  “ (distanceToMinimum_2 <= 99999) ” &&
  “ ((0 : Int) <= distanceToMaximum_2) ” &&
  “ (distanceToMaximum_2 <= 99999) ” &&
  “ (distanceToMinimum_2 = (minimumIndex_2 - index_2)) ” &&
  “ (distanceToMaximum_2 = (maximumIndex_2 - index_2)) ” &&
  “ (distanceToMinimum_2 <= width_2) ” &&
  “ (distanceToMaximum_2 <= width_2) ” &&
  “ (width_2 = distanceToMinimum_2) ” &&
  “ ((0 : Int) <= width_2) ” &&
  “ (width_2 <= 99999) ” &&
  “ ((0 : Int) <= maximumArea_2) ” &&
  “ (maximumArea_2 <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum_2))
  ** ((( &( "width" ) )) # Int |-> (distanceToMaximum_2))
  ** ((( &( "area" ) )) # Int |-> ((width_2 * currentHeight_2)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "index" ) )) # Int |-> (index_2))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight_2))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex_2))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex_2))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum_2))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width_2 * currentHeight_2)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (EX k_2 : Int, EX index_2 : Int, EX currentHeight_2 : Int, EX minimumIndex_2 : Int, EX maximumIndex_2 : Int, EX distanceToMinimum_2 : Int, EX distanceToMaximum_2 : Int, EX width_2 : Int, EX maximumArea_2 : Int,
  “ (distanceToMaximum_2 = distanceToMaximum_2) ” &&
  “ (maximumArea_2 <= INT_MAX) ” &&
  “ (distanceToMinimum_2 <= INT_MAX) ” &&
  “ (maximumIndex_2 <= INT_MAX) ” &&
  “ (minimumIndex_2 <= INT_MAX) ” &&
  “ (currentHeight_2 <= INT_MAX) ” &&
  “ (index_2 <= INT_MAX) ” &&
  “ (k_2 <= INT_MAX) ” &&
  “ (heightSize <= INT_MAX) ” &&
  “ ((width_2 * currentHeight_2) <= INT_MAX) ” &&
  “ (maximumArea_2 >= INT_MIN) ” &&
  “ (distanceToMinimum_2 >= INT_MIN) ” &&
  “ (maximumIndex_2 >= INT_MIN) ” &&
  “ (minimumIndex_2 >= INT_MIN) ” &&
  “ (currentHeight_2 >= INT_MIN) ” &&
  “ (index_2 >= INT_MIN) ” &&
  “ (k_2 >= INT_MIN) ” &&
  “ (heightSize >= INT_MIN) ” &&
  “ ((width_2 * currentHeight_2) >= INT_MIN) ” &&
  “ (index_2 < minimumIndex_2) ” &&
  “ ((width_2 * currentHeight_2) <= maximumArea_2) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k_2) ” &&
  “ (k_2 < heightSize) ” &&
  “ (index_2 = (Znth k_2 sorted_i (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth k_2 sorted_h (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth index_2 l (0 : Int))) ” &&
  “ ((0 : Int) <= index_2) ” &&
  “ (index_2 < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex_2) ” &&
  “ (minimumIndex_2 <= maximumIndex_2) ” &&
  “ (maximumIndex_2 < heightSize) ” &&
  “ ((0 : Int) <= currentHeight_2) ” &&
  “ (currentHeight_2 <= 10000) ” &&
  “ ((0 : Int) <= distanceToMinimum_2) ” &&
  “ (distanceToMinimum_2 <= 99999) ” &&
  “ ((0 : Int) <= distanceToMaximum_2) ” &&
  “ (distanceToMaximum_2 <= 99999) ” &&
  “ (distanceToMinimum_2 = (minimumIndex_2 - index_2)) ” &&
  “ (distanceToMaximum_2 = (maximumIndex_2 - index_2)) ” &&
  “ (distanceToMinimum_2 <= width_2) ” &&
  “ (distanceToMaximum_2 <= width_2) ” &&
  “ (width_2 = distanceToMinimum_2) ” &&
  “ ((0 : Int) <= width_2) ” &&
  “ (width_2 <= 99999) ” &&
  “ ((0 : Int) <= maximumArea_2) ” &&
  “ (maximumArea_2 <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum_2))
  ** ((( &( "width" ) )) # Int |-> (distanceToMaximum_2))
  ** ((( &( "area" ) )) # Int |-> ((width_2 * currentHeight_2)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "index" ) )) # Int |-> (index_2))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight_2))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex_2))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex_2))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum_2))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea_2))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))

noncomputable def maxAreaNLogN_entail_wit_7_2 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight) > maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i (0 : Int)))) (PreH9 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH10 : (currentHeight = (Znth index l (0 : Int)))) (PreH11 : ((0 : Int) <= index)) (PreH12 : (index < heightSize)) (PreH13 : ((0 : Int) <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : ((0 : Int) <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : ((0 : Int) <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : ((0 : Int) <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (minimumIndex - index))) (PreH23 : (distanceToMaximum = (maximumIndex - index))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMinimum)) (PreH27 : ((0 : Int) <= width)) (PreH28 : (width <= 99999)) (PreH29 : ((0 : Int) <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  (EX k_2 : Int, EX index_2 : Int, EX currentHeight_2 : Int, EX minimumIndex_2 : Int, EX maximumIndex_2 : Int, EX distanceToMinimum_2 : Int, EX distanceToMaximum_2 : Int, EX width_2 : Int, EX maximumArea_2 : Int,
  “ (distanceToMaximum_2 = distanceToMaximum_2) ” &&
  “ (distanceToMinimum_2 <= INT_MAX) ” &&
  “ (maximumIndex_2 <= INT_MAX) ” &&
  “ (minimumIndex_2 <= INT_MAX) ” &&
  “ (currentHeight_2 <= INT_MAX) ” &&
  “ (index_2 <= INT_MAX) ” &&
  “ (k_2 <= INT_MAX) ” &&
  “ (heightSize <= INT_MAX) ” &&
  “ ((width_2 * currentHeight_2) <= INT_MAX) ” &&
  “ (distanceToMinimum_2 >= INT_MIN) ” &&
  “ (maximumIndex_2 >= INT_MIN) ” &&
  “ (minimumIndex_2 >= INT_MIN) ” &&
  “ (currentHeight_2 >= INT_MIN) ” &&
  “ (index_2 >= INT_MIN) ” &&
  “ (k_2 >= INT_MIN) ” &&
  “ (heightSize >= INT_MIN) ” &&
  “ ((width_2 * currentHeight_2) >= INT_MIN) ” &&
  “ (index_2 < minimumIndex_2) ” &&
  “ ((width_2 * currentHeight_2) > maximumArea_2) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k_2) ” &&
  “ (k_2 < heightSize) ” &&
  “ (index_2 = (Znth k_2 sorted_i (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth k_2 sorted_h (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth index_2 l (0 : Int))) ” &&
  “ ((0 : Int) <= index_2) ” &&
  “ (index_2 < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex_2) ” &&
  “ (minimumIndex_2 <= maximumIndex_2) ” &&
  “ (maximumIndex_2 < heightSize) ” &&
  “ ((0 : Int) <= currentHeight_2) ” &&
  “ (currentHeight_2 <= 10000) ” &&
  “ ((0 : Int) <= distanceToMinimum_2) ” &&
  “ (distanceToMinimum_2 <= 99999) ” &&
  “ ((0 : Int) <= distanceToMaximum_2) ” &&
  “ (distanceToMaximum_2 <= 99999) ” &&
  “ (distanceToMinimum_2 = (minimumIndex_2 - index_2)) ” &&
  “ (distanceToMaximum_2 = (maximumIndex_2 - index_2)) ” &&
  “ (distanceToMinimum_2 <= width_2) ” &&
  “ (distanceToMaximum_2 <= width_2) ” &&
  “ (width_2 = distanceToMaximum_2) ” &&
  “ ((0 : Int) <= width_2) ” &&
  “ (width_2 <= 99999) ” &&
  “ ((0 : Int) <= maximumArea_2) ” &&
  “ (maximumArea_2 <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum_2))
  ** ((( &( "width" ) )) # Int |-> (distanceToMaximum_2))
  ** ((( &( "area" ) )) # Int |-> ((width_2 * currentHeight_2)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "index" ) )) # Int |-> (index_2))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight_2))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex_2))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex_2))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum_2))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width_2 * currentHeight_2)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (“ (distanceToMaximum = distanceToMaximum) ” &&
  “ (distanceToMinimum <= INT_MAX) ” &&
  “ (maximumIndex <= INT_MAX) ” &&
  “ (minimumIndex <= INT_MAX) ” &&
  “ (currentHeight <= INT_MAX) ” &&
  “ (index <= INT_MAX) ” &&
  “ (k <= INT_MAX) ” &&
  “ (heightSize <= INT_MAX) ” &&
  “ ((width * currentHeight) <= INT_MAX) ” &&
  “ (distanceToMinimum >= INT_MIN) ” &&
  “ (maximumIndex >= INT_MIN) ” &&
  “ (minimumIndex >= INT_MIN) ” &&
  “ (currentHeight >= INT_MIN) ” &&
  “ (index >= INT_MIN) ” &&
  “ (k >= INT_MIN) ” &&
  “ (heightSize >= INT_MIN) ” &&
  “ ((width * currentHeight) >= INT_MIN) ” &&
  “ (index < minimumIndex) ” &&
  “ ((width * currentHeight) > maximumArea) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k < heightSize) ” &&
  “ (index = (Znth k sorted_i (0 : Int))) ” &&
  “ (currentHeight = (Znth k sorted_h (0 : Int))) ” &&
  “ (currentHeight = (Znth index l (0 : Int))) ” &&
  “ ((0 : Int) <= index) ” &&
  “ (index < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= currentHeight) ” &&
  “ (currentHeight <= 10000) ” &&
  “ ((0 : Int) <= distanceToMinimum) ” &&
  “ (distanceToMinimum <= 99999) ” &&
  “ ((0 : Int) <= distanceToMaximum) ” &&
  “ (distanceToMaximum <= 99999) ” &&
  “ (distanceToMinimum = (minimumIndex - index)) ” &&
  “ (distanceToMaximum = (maximumIndex - index)) ” &&
  “ (distanceToMinimum <= width) ” &&
  “ (distanceToMaximum <= width) ” &&
  “ (width = distanceToMinimum) ” &&
  “ ((0 : Int) <= width) ” &&
  “ (width <= 99999) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (EX k_2 : Int, EX index_2 : Int, EX currentHeight_2 : Int, EX minimumIndex_2 : Int, EX maximumIndex_2 : Int, EX distanceToMinimum_2 : Int, EX distanceToMaximum_2 : Int, EX width_2 : Int, EX maximumArea_2 : Int,
  “ (distanceToMaximum_2 = distanceToMaximum_2) ” &&
  “ (maximumArea_2 <= INT_MAX) ” &&
  “ (distanceToMinimum_2 <= INT_MAX) ” &&
  “ (maximumIndex_2 <= INT_MAX) ” &&
  “ (minimumIndex_2 <= INT_MAX) ” &&
  “ (currentHeight_2 <= INT_MAX) ” &&
  “ (index_2 <= INT_MAX) ” &&
  “ (k_2 <= INT_MAX) ” &&
  “ (heightSize <= INT_MAX) ” &&
  “ ((width_2 * currentHeight_2) <= INT_MAX) ” &&
  “ (maximumArea_2 >= INT_MIN) ” &&
  “ (distanceToMinimum_2 >= INT_MIN) ” &&
  “ (maximumIndex_2 >= INT_MIN) ” &&
  “ (minimumIndex_2 >= INT_MIN) ” &&
  “ (currentHeight_2 >= INT_MIN) ” &&
  “ (index_2 >= INT_MIN) ” &&
  “ (k_2 >= INT_MIN) ” &&
  “ (heightSize >= INT_MIN) ” &&
  “ ((width_2 * currentHeight_2) >= INT_MIN) ” &&
  “ (index_2 < minimumIndex_2) ” &&
  “ ((width_2 * currentHeight_2) <= maximumArea_2) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k_2) ” &&
  “ (k_2 < heightSize) ” &&
  “ (index_2 = (Znth k_2 sorted_i (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth k_2 sorted_h (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth index_2 l (0 : Int))) ” &&
  “ ((0 : Int) <= index_2) ” &&
  “ (index_2 < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex_2) ” &&
  “ (minimumIndex_2 <= maximumIndex_2) ” &&
  “ (maximumIndex_2 < heightSize) ” &&
  “ ((0 : Int) <= currentHeight_2) ” &&
  “ (currentHeight_2 <= 10000) ” &&
  “ ((0 : Int) <= distanceToMinimum_2) ” &&
  “ (distanceToMinimum_2 <= 99999) ” &&
  “ ((0 : Int) <= distanceToMaximum_2) ” &&
  “ (distanceToMaximum_2 <= 99999) ” &&
  “ (distanceToMinimum_2 = (minimumIndex_2 - index_2)) ” &&
  “ (distanceToMaximum_2 = (maximumIndex_2 - index_2)) ” &&
  “ (distanceToMinimum_2 <= width_2) ” &&
  “ (distanceToMaximum_2 <= width_2) ” &&
  “ (width_2 = distanceToMaximum_2) ” &&
  “ ((0 : Int) <= width_2) ” &&
  “ (width_2 <= 99999) ” &&
  “ ((0 : Int) <= maximumArea_2) ” &&
  “ (maximumArea_2 <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum_2))
  ** ((( &( "width" ) )) # Int |-> (distanceToMaximum_2))
  ** ((( &( "area" ) )) # Int |-> ((width_2 * currentHeight_2)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "index" ) )) # Int |-> (index_2))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight_2))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex_2))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex_2))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum_2))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea_2))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))

noncomputable def maxAreaNLogN_entail_wit_7_3 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight) <= maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i (0 : Int)))) (PreH9 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH10 : (currentHeight = (Znth index l (0 : Int)))) (PreH11 : ((0 : Int) <= index)) (PreH12 : (index < heightSize)) (PreH13 : ((0 : Int) <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : ((0 : Int) <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : ((0 : Int) <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : ((0 : Int) <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (minimumIndex - index))) (PreH23 : (distanceToMaximum = (maximumIndex - index))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMaximum)) (PreH27 : ((0 : Int) <= width)) (PreH28 : (width <= 99999)) (PreH29 : ((0 : Int) <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  (EX k_2 : Int, EX index_2 : Int, EX currentHeight_2 : Int, EX minimumIndex_2 : Int, EX maximumIndex_2 : Int, EX distanceToMinimum_2 : Int, EX distanceToMaximum_2 : Int, EX width_2 : Int, EX maximumArea_2 : Int,
  “ (distanceToMaximum_2 = distanceToMaximum_2) ” &&
  “ (distanceToMinimum_2 <= INT_MAX) ” &&
  “ (maximumIndex_2 <= INT_MAX) ” &&
  “ (minimumIndex_2 <= INT_MAX) ” &&
  “ (currentHeight_2 <= INT_MAX) ” &&
  “ (index_2 <= INT_MAX) ” &&
  “ (k_2 <= INT_MAX) ” &&
  “ (heightSize <= INT_MAX) ” &&
  “ ((width_2 * currentHeight_2) <= INT_MAX) ” &&
  “ (distanceToMinimum_2 >= INT_MIN) ” &&
  “ (maximumIndex_2 >= INT_MIN) ” &&
  “ (minimumIndex_2 >= INT_MIN) ” &&
  “ (currentHeight_2 >= INT_MIN) ” &&
  “ (index_2 >= INT_MIN) ” &&
  “ (k_2 >= INT_MIN) ” &&
  “ (heightSize >= INT_MIN) ” &&
  “ ((width_2 * currentHeight_2) >= INT_MIN) ” &&
  “ (index_2 < minimumIndex_2) ” &&
  “ ((width_2 * currentHeight_2) > maximumArea_2) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k_2) ” &&
  “ (k_2 < heightSize) ” &&
  “ (index_2 = (Znth k_2 sorted_i (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth k_2 sorted_h (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth index_2 l (0 : Int))) ” &&
  “ ((0 : Int) <= index_2) ” &&
  “ (index_2 < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex_2) ” &&
  “ (minimumIndex_2 <= maximumIndex_2) ” &&
  “ (maximumIndex_2 < heightSize) ” &&
  “ ((0 : Int) <= currentHeight_2) ” &&
  “ (currentHeight_2 <= 10000) ” &&
  “ ((0 : Int) <= distanceToMinimum_2) ” &&
  “ (distanceToMinimum_2 <= 99999) ” &&
  “ ((0 : Int) <= distanceToMaximum_2) ” &&
  “ (distanceToMaximum_2 <= 99999) ” &&
  “ (distanceToMinimum_2 = (minimumIndex_2 - index_2)) ” &&
  “ (distanceToMaximum_2 = (maximumIndex_2 - index_2)) ” &&
  “ (distanceToMinimum_2 <= width_2) ” &&
  “ (distanceToMaximum_2 <= width_2) ” &&
  “ (width_2 = distanceToMinimum_2) ” &&
  “ ((0 : Int) <= width_2) ” &&
  “ (width_2 <= 99999) ” &&
  “ ((0 : Int) <= maximumArea_2) ” &&
  “ (maximumArea_2 <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum_2))
  ** ((( &( "width" ) )) # Int |-> (distanceToMaximum_2))
  ** ((( &( "area" ) )) # Int |-> ((width_2 * currentHeight_2)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "index" ) )) # Int |-> (index_2))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight_2))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex_2))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex_2))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum_2))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width_2 * currentHeight_2)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (“ (distanceToMaximum = distanceToMaximum) ” &&
  “ (maximumArea <= INT_MAX) ” &&
  “ (distanceToMinimum <= INT_MAX) ” &&
  “ (maximumIndex <= INT_MAX) ” &&
  “ (minimumIndex <= INT_MAX) ” &&
  “ (currentHeight <= INT_MAX) ” &&
  “ (index <= INT_MAX) ” &&
  “ (k <= INT_MAX) ” &&
  “ (heightSize <= INT_MAX) ” &&
  “ ((width * currentHeight) <= INT_MAX) ” &&
  “ (maximumArea >= INT_MIN) ” &&
  “ (distanceToMinimum >= INT_MIN) ” &&
  “ (maximumIndex >= INT_MIN) ” &&
  “ (minimumIndex >= INT_MIN) ” &&
  “ (currentHeight >= INT_MIN) ” &&
  “ (index >= INT_MIN) ” &&
  “ (k >= INT_MIN) ” &&
  “ (heightSize >= INT_MIN) ” &&
  “ ((width * currentHeight) >= INT_MIN) ” &&
  “ (index < minimumIndex) ” &&
  “ ((width * currentHeight) <= maximumArea) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k < heightSize) ” &&
  “ (index = (Znth k sorted_i (0 : Int))) ” &&
  “ (currentHeight = (Znth k sorted_h (0 : Int))) ” &&
  “ (currentHeight = (Znth index l (0 : Int))) ” &&
  “ ((0 : Int) <= index) ” &&
  “ (index < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= currentHeight) ” &&
  “ (currentHeight <= 10000) ” &&
  “ ((0 : Int) <= distanceToMinimum) ” &&
  “ (distanceToMinimum <= 99999) ” &&
  “ ((0 : Int) <= distanceToMaximum) ” &&
  “ (distanceToMaximum <= 99999) ” &&
  “ (distanceToMinimum = (minimumIndex - index)) ” &&
  “ (distanceToMaximum = (maximumIndex - index)) ” &&
  “ (distanceToMinimum <= width) ” &&
  “ (distanceToMaximum <= width) ” &&
  “ (width = distanceToMaximum) ” &&
  “ ((0 : Int) <= width) ” &&
  “ (width <= 99999) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (EX k_2 : Int, EX index_2 : Int, EX currentHeight_2 : Int, EX minimumIndex_2 : Int, EX maximumIndex_2 : Int, EX distanceToMinimum_2 : Int, EX distanceToMaximum_2 : Int, EX width_2 : Int, EX maximumArea_2 : Int,
  “ (distanceToMaximum_2 = distanceToMaximum_2) ” &&
  “ (maximumArea_2 <= INT_MAX) ” &&
  “ (distanceToMinimum_2 <= INT_MAX) ” &&
  “ (maximumIndex_2 <= INT_MAX) ” &&
  “ (minimumIndex_2 <= INT_MAX) ” &&
  “ (currentHeight_2 <= INT_MAX) ” &&
  “ (index_2 <= INT_MAX) ” &&
  “ (k_2 <= INT_MAX) ” &&
  “ (heightSize <= INT_MAX) ” &&
  “ ((width_2 * currentHeight_2) <= INT_MAX) ” &&
  “ (maximumArea_2 >= INT_MIN) ” &&
  “ (distanceToMinimum_2 >= INT_MIN) ” &&
  “ (maximumIndex_2 >= INT_MIN) ” &&
  “ (minimumIndex_2 >= INT_MIN) ” &&
  “ (currentHeight_2 >= INT_MIN) ” &&
  “ (index_2 >= INT_MIN) ” &&
  “ (k_2 >= INT_MIN) ” &&
  “ (heightSize >= INT_MIN) ” &&
  “ ((width_2 * currentHeight_2) >= INT_MIN) ” &&
  “ (index_2 < minimumIndex_2) ” &&
  “ ((width_2 * currentHeight_2) <= maximumArea_2) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k_2) ” &&
  “ (k_2 < heightSize) ” &&
  “ (index_2 = (Znth k_2 sorted_i (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth k_2 sorted_h (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth index_2 l (0 : Int))) ” &&
  “ ((0 : Int) <= index_2) ” &&
  “ (index_2 < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex_2) ” &&
  “ (minimumIndex_2 <= maximumIndex_2) ” &&
  “ (maximumIndex_2 < heightSize) ” &&
  “ ((0 : Int) <= currentHeight_2) ” &&
  “ (currentHeight_2 <= 10000) ” &&
  “ ((0 : Int) <= distanceToMinimum_2) ” &&
  “ (distanceToMinimum_2 <= 99999) ” &&
  “ ((0 : Int) <= distanceToMaximum_2) ” &&
  “ (distanceToMaximum_2 <= 99999) ” &&
  “ (distanceToMinimum_2 = (minimumIndex_2 - index_2)) ” &&
  “ (distanceToMaximum_2 = (maximumIndex_2 - index_2)) ” &&
  “ (distanceToMinimum_2 <= width_2) ” &&
  “ (distanceToMaximum_2 <= width_2) ” &&
  “ (width_2 = distanceToMinimum_2) ” &&
  “ ((0 : Int) <= width_2) ” &&
  “ (width_2 <= 99999) ” &&
  “ ((0 : Int) <= maximumArea_2) ” &&
  “ (maximumArea_2 <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum_2))
  ** ((( &( "width" ) )) # Int |-> (distanceToMaximum_2))
  ** ((( &( "area" ) )) # Int |-> ((width_2 * currentHeight_2)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "index" ) )) # Int |-> (index_2))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight_2))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex_2))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex_2))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum_2))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea_2))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))

noncomputable def maxAreaNLogN_entail_wit_7_4 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index < minimumIndex)) (PreH2 : ((width * currentHeight) <= maximumArea)) (PreH3 : (2 <= heightSize)) (PreH4 : (heightSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = heightSize)) (PreH6 : (1 <= k)) (PreH7 : (k < heightSize)) (PreH8 : (index = (Znth k sorted_i (0 : Int)))) (PreH9 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH10 : (currentHeight = (Znth index l (0 : Int)))) (PreH11 : ((0 : Int) <= index)) (PreH12 : (index < heightSize)) (PreH13 : ((0 : Int) <= minimumIndex)) (PreH14 : (minimumIndex <= maximumIndex)) (PreH15 : (maximumIndex < heightSize)) (PreH16 : ((0 : Int) <= currentHeight)) (PreH17 : (currentHeight <= 10000)) (PreH18 : ((0 : Int) <= distanceToMinimum)) (PreH19 : (distanceToMinimum <= 99999)) (PreH20 : ((0 : Int) <= distanceToMaximum)) (PreH21 : (distanceToMaximum <= 99999)) (PreH22 : (distanceToMinimum = (minimumIndex - index))) (PreH23 : (distanceToMaximum = (maximumIndex - index))) (PreH24 : (distanceToMinimum <= width)) (PreH25 : (distanceToMaximum <= width)) (PreH26 : (width = distanceToMinimum)) (PreH27 : ((0 : Int) <= width)) (PreH28 : (width <= 99999)) (PreH29 : ((0 : Int) <= maximumArea)) (PreH30 : (maximumArea <= 999990000)) (PreH31 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH32 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH33 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  (EX k_2 : Int, EX index_2 : Int, EX currentHeight_2 : Int, EX minimumIndex_2 : Int, EX maximumIndex_2 : Int, EX distanceToMinimum_2 : Int, EX distanceToMaximum_2 : Int, EX width_2 : Int, EX maximumArea_2 : Int,
  “ (distanceToMaximum_2 = distanceToMaximum_2) ” &&
  “ (distanceToMinimum_2 <= INT_MAX) ” &&
  “ (maximumIndex_2 <= INT_MAX) ” &&
  “ (minimumIndex_2 <= INT_MAX) ” &&
  “ (currentHeight_2 <= INT_MAX) ” &&
  “ (index_2 <= INT_MAX) ” &&
  “ (k_2 <= INT_MAX) ” &&
  “ (heightSize <= INT_MAX) ” &&
  “ ((width_2 * currentHeight_2) <= INT_MAX) ” &&
  “ (distanceToMinimum_2 >= INT_MIN) ” &&
  “ (maximumIndex_2 >= INT_MIN) ” &&
  “ (minimumIndex_2 >= INT_MIN) ” &&
  “ (currentHeight_2 >= INT_MIN) ” &&
  “ (index_2 >= INT_MIN) ” &&
  “ (k_2 >= INT_MIN) ” &&
  “ (heightSize >= INT_MIN) ” &&
  “ ((width_2 * currentHeight_2) >= INT_MIN) ” &&
  “ (index_2 < minimumIndex_2) ” &&
  “ ((width_2 * currentHeight_2) > maximumArea_2) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k_2) ” &&
  “ (k_2 < heightSize) ” &&
  “ (index_2 = (Znth k_2 sorted_i (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth k_2 sorted_h (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth index_2 l (0 : Int))) ” &&
  “ ((0 : Int) <= index_2) ” &&
  “ (index_2 < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex_2) ” &&
  “ (minimumIndex_2 <= maximumIndex_2) ” &&
  “ (maximumIndex_2 < heightSize) ” &&
  “ ((0 : Int) <= currentHeight_2) ” &&
  “ (currentHeight_2 <= 10000) ” &&
  “ ((0 : Int) <= distanceToMinimum_2) ” &&
  “ (distanceToMinimum_2 <= 99999) ” &&
  “ ((0 : Int) <= distanceToMaximum_2) ” &&
  “ (distanceToMaximum_2 <= 99999) ” &&
  “ (distanceToMinimum_2 = (minimumIndex_2 - index_2)) ” &&
  “ (distanceToMaximum_2 = (maximumIndex_2 - index_2)) ” &&
  “ (distanceToMinimum_2 <= width_2) ” &&
  “ (distanceToMaximum_2 <= width_2) ” &&
  “ (width_2 = distanceToMaximum_2) ” &&
  “ ((0 : Int) <= width_2) ” &&
  “ (width_2 <= 99999) ” &&
  “ ((0 : Int) <= maximumArea_2) ” &&
  “ (maximumArea_2 <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum_2))
  ** ((( &( "width" ) )) # Int |-> (distanceToMaximum_2))
  ** ((( &( "area" ) )) # Int |-> ((width_2 * currentHeight_2)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "index" ) )) # Int |-> (index_2))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight_2))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex_2))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex_2))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum_2))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width_2 * currentHeight_2)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (EX k_2 : Int, EX index_2 : Int, EX currentHeight_2 : Int, EX minimumIndex_2 : Int, EX maximumIndex_2 : Int, EX distanceToMinimum_2 : Int, EX distanceToMaximum_2 : Int, EX width_2 : Int, EX maximumArea_2 : Int,
  “ (distanceToMaximum_2 = distanceToMaximum_2) ” &&
  “ (maximumArea_2 <= INT_MAX) ” &&
  “ (distanceToMinimum_2 <= INT_MAX) ” &&
  “ (maximumIndex_2 <= INT_MAX) ” &&
  “ (minimumIndex_2 <= INT_MAX) ” &&
  “ (currentHeight_2 <= INT_MAX) ” &&
  “ (index_2 <= INT_MAX) ” &&
  “ (k_2 <= INT_MAX) ” &&
  “ (heightSize <= INT_MAX) ” &&
  “ ((width_2 * currentHeight_2) <= INT_MAX) ” &&
  “ (maximumArea_2 >= INT_MIN) ” &&
  “ (distanceToMinimum_2 >= INT_MIN) ” &&
  “ (maximumIndex_2 >= INT_MIN) ” &&
  “ (minimumIndex_2 >= INT_MIN) ” &&
  “ (currentHeight_2 >= INT_MIN) ” &&
  “ (index_2 >= INT_MIN) ” &&
  “ (k_2 >= INT_MIN) ” &&
  “ (heightSize >= INT_MIN) ” &&
  “ ((width_2 * currentHeight_2) >= INT_MIN) ” &&
  “ (index_2 < minimumIndex_2) ” &&
  “ ((width_2 * currentHeight_2) <= maximumArea_2) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k_2) ” &&
  “ (k_2 < heightSize) ” &&
  “ (index_2 = (Znth k_2 sorted_i (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth k_2 sorted_h (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth index_2 l (0 : Int))) ” &&
  “ ((0 : Int) <= index_2) ” &&
  “ (index_2 < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex_2) ” &&
  “ (minimumIndex_2 <= maximumIndex_2) ” &&
  “ (maximumIndex_2 < heightSize) ” &&
  “ ((0 : Int) <= currentHeight_2) ” &&
  “ (currentHeight_2 <= 10000) ” &&
  “ ((0 : Int) <= distanceToMinimum_2) ” &&
  “ (distanceToMinimum_2 <= 99999) ” &&
  “ ((0 : Int) <= distanceToMaximum_2) ” &&
  “ (distanceToMaximum_2 <= 99999) ” &&
  “ (distanceToMinimum_2 = (minimumIndex_2 - index_2)) ” &&
  “ (distanceToMaximum_2 = (maximumIndex_2 - index_2)) ” &&
  “ (distanceToMinimum_2 <= width_2) ” &&
  “ (distanceToMaximum_2 <= width_2) ” &&
  “ (width_2 = distanceToMaximum_2) ” &&
  “ ((0 : Int) <= width_2) ” &&
  “ (width_2 <= 99999) ” &&
  “ ((0 : Int) <= maximumArea_2) ” &&
  “ (maximumArea_2 <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum_2))
  ** ((( &( "width" ) )) # Int |-> (distanceToMaximum_2))
  ** ((( &( "area" ) )) # Int |-> ((width_2 * currentHeight_2)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "index" ) )) # Int |-> (index_2))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight_2))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex_2))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex_2))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum_2))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea_2))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (“ (distanceToMaximum = distanceToMaximum) ” &&
  “ (maximumArea <= INT_MAX) ” &&
  “ (distanceToMinimum <= INT_MAX) ” &&
  “ (maximumIndex <= INT_MAX) ” &&
  “ (minimumIndex <= INT_MAX) ” &&
  “ (currentHeight <= INT_MAX) ” &&
  “ (index <= INT_MAX) ” &&
  “ (k <= INT_MAX) ” &&
  “ (heightSize <= INT_MAX) ” &&
  “ ((width * currentHeight) <= INT_MAX) ” &&
  “ (maximumArea >= INT_MIN) ” &&
  “ (distanceToMinimum >= INT_MIN) ” &&
  “ (maximumIndex >= INT_MIN) ” &&
  “ (minimumIndex >= INT_MIN) ” &&
  “ (currentHeight >= INT_MIN) ” &&
  “ (index >= INT_MIN) ” &&
  “ (k >= INT_MIN) ” &&
  “ (heightSize >= INT_MIN) ” &&
  “ ((width * currentHeight) >= INT_MIN) ” &&
  “ (index < minimumIndex) ” &&
  “ ((width * currentHeight) <= maximumArea) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k < heightSize) ” &&
  “ (index = (Znth k sorted_i (0 : Int))) ” &&
  “ (currentHeight = (Znth k sorted_h (0 : Int))) ” &&
  “ (currentHeight = (Znth index l (0 : Int))) ” &&
  “ ((0 : Int) <= index) ” &&
  “ (index < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= currentHeight) ” &&
  “ (currentHeight <= 10000) ” &&
  “ ((0 : Int) <= distanceToMinimum) ” &&
  “ (distanceToMinimum <= 99999) ” &&
  “ ((0 : Int) <= distanceToMaximum) ” &&
  “ (distanceToMaximum <= 99999) ” &&
  “ (distanceToMinimum = (minimumIndex - index)) ” &&
  “ (distanceToMaximum = (maximumIndex - index)) ” &&
  “ (distanceToMinimum <= width) ” &&
  “ (distanceToMaximum <= width) ” &&
  “ (width = distanceToMinimum) ” &&
  “ ((0 : Int) <= width) ” &&
  “ (width <= 99999) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))

noncomputable def maxAreaNLogN_entail_wit_8_1 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  (“ (distanceToMinimum = distanceToMinimum) ” &&
  “ (distanceToMaximum <= INT_MAX) ” &&
  “ (maximumIndex <= INT_MAX) ” &&
  “ (minimumIndex <= INT_MAX) ” &&
  “ (currentHeight <= INT_MAX) ” &&
  “ (index <= INT_MAX) ” &&
  “ (k <= INT_MAX) ” &&
  “ (heightSize <= INT_MAX) ” &&
  “ ((width * currentHeight) <= INT_MAX) ” &&
  “ (distanceToMaximum >= INT_MIN) ” &&
  “ (maximumIndex >= INT_MIN) ” &&
  “ (minimumIndex >= INT_MIN) ” &&
  “ (currentHeight >= INT_MIN) ” &&
  “ (index >= INT_MIN) ” &&
  “ (k >= INT_MIN) ” &&
  “ (heightSize >= INT_MIN) ” &&
  “ ((width * currentHeight) >= INT_MIN) ” &&
  “ (index > maximumIndex) ” &&
  “ (index >= minimumIndex) ” &&
  “ ((width * currentHeight) > maximumArea) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k < heightSize) ” &&
  “ (index = (Znth k sorted_i (0 : Int))) ” &&
  “ (currentHeight = (Znth k sorted_h (0 : Int))) ” &&
  “ (currentHeight = (Znth index l (0 : Int))) ” &&
  “ ((0 : Int) <= index) ” &&
  “ (index < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= currentHeight) ” &&
  “ (currentHeight <= 10000) ” &&
  “ ((0 : Int) <= distanceToMinimum) ” &&
  “ (distanceToMinimum <= 99999) ” &&
  “ ((0 : Int) <= distanceToMaximum) ” &&
  “ (distanceToMaximum <= 99999) ” &&
  “ (distanceToMinimum = (index - minimumIndex)) ” &&
  “ (distanceToMaximum = (index - maximumIndex)) ” &&
  “ (distanceToMinimum <= width) ” &&
  “ (distanceToMaximum <= width) ” &&
  “ (width = distanceToMaximum) ” &&
  “ ((0 : Int) <= width) ” &&
  “ (width <= 99999) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "width" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (EX k_2 : Int, EX index_2 : Int, EX currentHeight_2 : Int, EX minimumIndex_2 : Int, EX maximumIndex_2 : Int, EX distanceToMinimum_2 : Int, EX distanceToMaximum_2 : Int, EX width_2 : Int, EX maximumArea_2 : Int,
  “ (distanceToMinimum_2 = distanceToMinimum_2) ” &&
  “ (distanceToMaximum_2 <= INT_MAX) ” &&
  “ (maximumIndex_2 <= INT_MAX) ” &&
  “ (minimumIndex_2 <= INT_MAX) ” &&
  “ (currentHeight_2 <= INT_MAX) ” &&
  “ (index_2 <= INT_MAX) ” &&
  “ (k_2 <= INT_MAX) ” &&
  “ (heightSize <= INT_MAX) ” &&
  “ ((width_2 * currentHeight_2) <= INT_MAX) ” &&
  “ (distanceToMaximum_2 >= INT_MIN) ” &&
  “ (maximumIndex_2 >= INT_MIN) ” &&
  “ (minimumIndex_2 >= INT_MIN) ” &&
  “ (currentHeight_2 >= INT_MIN) ” &&
  “ (index_2 >= INT_MIN) ” &&
  “ (k_2 >= INT_MIN) ” &&
  “ (heightSize >= INT_MIN) ” &&
  “ ((width_2 * currentHeight_2) >= INT_MIN) ” &&
  “ (index_2 > maximumIndex_2) ” &&
  “ (index_2 >= minimumIndex_2) ” &&
  “ ((width_2 * currentHeight_2) > maximumArea_2) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k_2) ” &&
  “ (k_2 < heightSize) ” &&
  “ (index_2 = (Znth k_2 sorted_i (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth k_2 sorted_h (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth index_2 l (0 : Int))) ” &&
  “ ((0 : Int) <= index_2) ” &&
  “ (index_2 < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex_2) ” &&
  “ (minimumIndex_2 <= maximumIndex_2) ” &&
  “ (maximumIndex_2 < heightSize) ” &&
  “ ((0 : Int) <= currentHeight_2) ” &&
  “ (currentHeight_2 <= 10000) ” &&
  “ ((0 : Int) <= distanceToMinimum_2) ” &&
  “ (distanceToMinimum_2 <= 99999) ” &&
  “ ((0 : Int) <= distanceToMaximum_2) ” &&
  “ (distanceToMaximum_2 <= 99999) ” &&
  “ (distanceToMinimum_2 = (index_2 - minimumIndex_2)) ” &&
  “ (distanceToMaximum_2 = (index_2 - maximumIndex_2)) ” &&
  “ (distanceToMinimum_2 <= width_2) ” &&
  “ (distanceToMaximum_2 <= width_2) ” &&
  “ (width_2 = distanceToMinimum_2) ” &&
  “ ((0 : Int) <= width_2) ” &&
  “ (width_2 <= 99999) ” &&
  “ ((0 : Int) <= maximumArea_2) ” &&
  “ (maximumArea_2 <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum_2))
  ** ((( &( "width" ) )) # Int |-> (distanceToMinimum_2))
  ** ((( &( "area" ) )) # Int |-> ((width_2 * currentHeight_2)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "index" ) )) # Int |-> (index_2))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight_2))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex_2))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex_2))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum_2))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width_2 * currentHeight_2)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (EX k_2 : Int, EX index_2 : Int, EX currentHeight_2 : Int, EX minimumIndex_2 : Int, EX maximumIndex_2 : Int, EX distanceToMinimum_2 : Int, EX distanceToMaximum_2 : Int, EX width_2 : Int, EX maximumArea_2 : Int,
  “ (distanceToMinimum_2 = distanceToMinimum_2) ” &&
  “ (maximumArea_2 <= INT_MAX) ” &&
  “ (distanceToMaximum_2 <= INT_MAX) ” &&
  “ (maximumIndex_2 <= INT_MAX) ” &&
  “ (minimumIndex_2 <= INT_MAX) ” &&
  “ (currentHeight_2 <= INT_MAX) ” &&
  “ (index_2 <= INT_MAX) ” &&
  “ (k_2 <= INT_MAX) ” &&
  “ (heightSize <= INT_MAX) ” &&
  “ ((width_2 * currentHeight_2) <= INT_MAX) ” &&
  “ (maximumArea_2 >= INT_MIN) ” &&
  “ (distanceToMaximum_2 >= INT_MIN) ” &&
  “ (maximumIndex_2 >= INT_MIN) ” &&
  “ (minimumIndex_2 >= INT_MIN) ” &&
  “ (currentHeight_2 >= INT_MIN) ” &&
  “ (index_2 >= INT_MIN) ” &&
  “ (k_2 >= INT_MIN) ” &&
  “ (heightSize >= INT_MIN) ” &&
  “ ((width_2 * currentHeight_2) >= INT_MIN) ” &&
  “ (index_2 > maximumIndex_2) ” &&
  “ (index_2 >= minimumIndex_2) ” &&
  “ ((width_2 * currentHeight_2) <= maximumArea_2) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k_2) ” &&
  “ (k_2 < heightSize) ” &&
  “ (index_2 = (Znth k_2 sorted_i (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth k_2 sorted_h (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth index_2 l (0 : Int))) ” &&
  “ ((0 : Int) <= index_2) ” &&
  “ (index_2 < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex_2) ” &&
  “ (minimumIndex_2 <= maximumIndex_2) ” &&
  “ (maximumIndex_2 < heightSize) ” &&
  “ ((0 : Int) <= currentHeight_2) ” &&
  “ (currentHeight_2 <= 10000) ” &&
  “ ((0 : Int) <= distanceToMinimum_2) ” &&
  “ (distanceToMinimum_2 <= 99999) ” &&
  “ ((0 : Int) <= distanceToMaximum_2) ” &&
  “ (distanceToMaximum_2 <= 99999) ” &&
  “ (distanceToMinimum_2 = (index_2 - minimumIndex_2)) ” &&
  “ (distanceToMaximum_2 = (index_2 - maximumIndex_2)) ” &&
  “ (distanceToMinimum_2 <= width_2) ” &&
  “ (distanceToMaximum_2 <= width_2) ” &&
  “ (width_2 = distanceToMinimum_2) ” &&
  “ ((0 : Int) <= width_2) ” &&
  “ (width_2 <= 99999) ” &&
  “ ((0 : Int) <= maximumArea_2) ” &&
  “ (maximumArea_2 <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum_2))
  ** ((( &( "width" ) )) # Int |-> (distanceToMinimum_2))
  ** ((( &( "area" ) )) # Int |-> ((width_2 * currentHeight_2)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "index" ) )) # Int |-> (index_2))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight_2))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex_2))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex_2))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum_2))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea_2))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))

noncomputable def maxAreaNLogN_entail_wit_8_2 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  (EX k_2 : Int, EX index_2 : Int, EX currentHeight_2 : Int, EX minimumIndex_2 : Int, EX maximumIndex_2 : Int, EX distanceToMinimum_2 : Int, EX distanceToMaximum_2 : Int, EX width_2 : Int, EX maximumArea_2 : Int,
  “ (distanceToMinimum_2 = distanceToMinimum_2) ” &&
  “ (distanceToMaximum_2 <= INT_MAX) ” &&
  “ (maximumIndex_2 <= INT_MAX) ” &&
  “ (minimumIndex_2 <= INT_MAX) ” &&
  “ (currentHeight_2 <= INT_MAX) ” &&
  “ (index_2 <= INT_MAX) ” &&
  “ (k_2 <= INT_MAX) ” &&
  “ (heightSize <= INT_MAX) ” &&
  “ ((width_2 * currentHeight_2) <= INT_MAX) ” &&
  “ (distanceToMaximum_2 >= INT_MIN) ” &&
  “ (maximumIndex_2 >= INT_MIN) ” &&
  “ (minimumIndex_2 >= INT_MIN) ” &&
  “ (currentHeight_2 >= INT_MIN) ” &&
  “ (index_2 >= INT_MIN) ” &&
  “ (k_2 >= INT_MIN) ” &&
  “ (heightSize >= INT_MIN) ” &&
  “ ((width_2 * currentHeight_2) >= INT_MIN) ” &&
  “ (index_2 > maximumIndex_2) ” &&
  “ (index_2 >= minimumIndex_2) ” &&
  “ ((width_2 * currentHeight_2) > maximumArea_2) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k_2) ” &&
  “ (k_2 < heightSize) ” &&
  “ (index_2 = (Znth k_2 sorted_i (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth k_2 sorted_h (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth index_2 l (0 : Int))) ” &&
  “ ((0 : Int) <= index_2) ” &&
  “ (index_2 < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex_2) ” &&
  “ (minimumIndex_2 <= maximumIndex_2) ” &&
  “ (maximumIndex_2 < heightSize) ” &&
  “ ((0 : Int) <= currentHeight_2) ” &&
  “ (currentHeight_2 <= 10000) ” &&
  “ ((0 : Int) <= distanceToMinimum_2) ” &&
  “ (distanceToMinimum_2 <= 99999) ” &&
  “ ((0 : Int) <= distanceToMaximum_2) ” &&
  “ (distanceToMaximum_2 <= 99999) ” &&
  “ (distanceToMinimum_2 = (index_2 - minimumIndex_2)) ” &&
  “ (distanceToMaximum_2 = (index_2 - maximumIndex_2)) ” &&
  “ (distanceToMinimum_2 <= width_2) ” &&
  “ (distanceToMaximum_2 <= width_2) ” &&
  “ (width_2 = distanceToMaximum_2) ” &&
  “ ((0 : Int) <= width_2) ” &&
  “ (width_2 <= 99999) ” &&
  “ ((0 : Int) <= maximumArea_2) ” &&
  “ (maximumArea_2 <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum_2))
  ** ((( &( "width" ) )) # Int |-> (distanceToMinimum_2))
  ** ((( &( "area" ) )) # Int |-> ((width_2 * currentHeight_2)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "index" ) )) # Int |-> (index_2))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight_2))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex_2))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex_2))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum_2))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width_2 * currentHeight_2)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (“ (distanceToMinimum = distanceToMinimum) ” &&
  “ (distanceToMaximum <= INT_MAX) ” &&
  “ (maximumIndex <= INT_MAX) ” &&
  “ (minimumIndex <= INT_MAX) ” &&
  “ (currentHeight <= INT_MAX) ” &&
  “ (index <= INT_MAX) ” &&
  “ (k <= INT_MAX) ” &&
  “ (heightSize <= INT_MAX) ” &&
  “ ((width * currentHeight) <= INT_MAX) ” &&
  “ (distanceToMaximum >= INT_MIN) ” &&
  “ (maximumIndex >= INT_MIN) ” &&
  “ (minimumIndex >= INT_MIN) ” &&
  “ (currentHeight >= INT_MIN) ” &&
  “ (index >= INT_MIN) ” &&
  “ (k >= INT_MIN) ” &&
  “ (heightSize >= INT_MIN) ” &&
  “ ((width * currentHeight) >= INT_MIN) ” &&
  “ (index > maximumIndex) ” &&
  “ (index >= minimumIndex) ” &&
  “ ((width * currentHeight) > maximumArea) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k < heightSize) ” &&
  “ (index = (Znth k sorted_i (0 : Int))) ” &&
  “ (currentHeight = (Znth k sorted_h (0 : Int))) ” &&
  “ (currentHeight = (Znth index l (0 : Int))) ” &&
  “ ((0 : Int) <= index) ” &&
  “ (index < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= currentHeight) ” &&
  “ (currentHeight <= 10000) ” &&
  “ ((0 : Int) <= distanceToMinimum) ” &&
  “ (distanceToMinimum <= 99999) ” &&
  “ ((0 : Int) <= distanceToMaximum) ” &&
  “ (distanceToMaximum <= 99999) ” &&
  “ (distanceToMinimum = (index - minimumIndex)) ” &&
  “ (distanceToMaximum = (index - maximumIndex)) ” &&
  “ (distanceToMinimum <= width) ” &&
  “ (distanceToMaximum <= width) ” &&
  “ (width = distanceToMinimum) ” &&
  “ ((0 : Int) <= width) ” &&
  “ (width <= 99999) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "width" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width * currentHeight)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (EX k_2 : Int, EX index_2 : Int, EX currentHeight_2 : Int, EX minimumIndex_2 : Int, EX maximumIndex_2 : Int, EX distanceToMinimum_2 : Int, EX distanceToMaximum_2 : Int, EX width_2 : Int, EX maximumArea_2 : Int,
  “ (distanceToMinimum_2 = distanceToMinimum_2) ” &&
  “ (maximumArea_2 <= INT_MAX) ” &&
  “ (distanceToMaximum_2 <= INT_MAX) ” &&
  “ (maximumIndex_2 <= INT_MAX) ” &&
  “ (minimumIndex_2 <= INT_MAX) ” &&
  “ (currentHeight_2 <= INT_MAX) ” &&
  “ (index_2 <= INT_MAX) ” &&
  “ (k_2 <= INT_MAX) ” &&
  “ (heightSize <= INT_MAX) ” &&
  “ ((width_2 * currentHeight_2) <= INT_MAX) ” &&
  “ (maximumArea_2 >= INT_MIN) ” &&
  “ (distanceToMaximum_2 >= INT_MIN) ” &&
  “ (maximumIndex_2 >= INT_MIN) ” &&
  “ (minimumIndex_2 >= INT_MIN) ” &&
  “ (currentHeight_2 >= INT_MIN) ” &&
  “ (index_2 >= INT_MIN) ” &&
  “ (k_2 >= INT_MIN) ” &&
  “ (heightSize >= INT_MIN) ” &&
  “ ((width_2 * currentHeight_2) >= INT_MIN) ” &&
  “ (index_2 > maximumIndex_2) ” &&
  “ (index_2 >= minimumIndex_2) ” &&
  “ ((width_2 * currentHeight_2) <= maximumArea_2) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k_2) ” &&
  “ (k_2 < heightSize) ” &&
  “ (index_2 = (Znth k_2 sorted_i (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth k_2 sorted_h (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth index_2 l (0 : Int))) ” &&
  “ ((0 : Int) <= index_2) ” &&
  “ (index_2 < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex_2) ” &&
  “ (minimumIndex_2 <= maximumIndex_2) ” &&
  “ (maximumIndex_2 < heightSize) ” &&
  “ ((0 : Int) <= currentHeight_2) ” &&
  “ (currentHeight_2 <= 10000) ” &&
  “ ((0 : Int) <= distanceToMinimum_2) ” &&
  “ (distanceToMinimum_2 <= 99999) ” &&
  “ ((0 : Int) <= distanceToMaximum_2) ” &&
  “ (distanceToMaximum_2 <= 99999) ” &&
  “ (distanceToMinimum_2 = (index_2 - minimumIndex_2)) ” &&
  “ (distanceToMaximum_2 = (index_2 - maximumIndex_2)) ” &&
  “ (distanceToMinimum_2 <= width_2) ” &&
  “ (distanceToMaximum_2 <= width_2) ” &&
  “ (width_2 = distanceToMaximum_2) ” &&
  “ ((0 : Int) <= width_2) ” &&
  “ (width_2 <= 99999) ” &&
  “ ((0 : Int) <= maximumArea_2) ” &&
  “ (maximumArea_2 <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum_2))
  ** ((( &( "width" ) )) # Int |-> (distanceToMinimum_2))
  ** ((( &( "area" ) )) # Int |-> ((width_2 * currentHeight_2)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "index" ) )) # Int |-> (index_2))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight_2))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex_2))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex_2))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum_2))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea_2))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))

noncomputable def maxAreaNLogN_entail_wit_8_3 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  (EX k_2 : Int, EX index_2 : Int, EX currentHeight_2 : Int, EX minimumIndex_2 : Int, EX maximumIndex_2 : Int, EX distanceToMinimum_2 : Int, EX distanceToMaximum_2 : Int, EX width_2 : Int, EX maximumArea_2 : Int,
  “ (distanceToMinimum_2 = distanceToMinimum_2) ” &&
  “ (distanceToMaximum_2 <= INT_MAX) ” &&
  “ (maximumIndex_2 <= INT_MAX) ” &&
  “ (minimumIndex_2 <= INT_MAX) ” &&
  “ (currentHeight_2 <= INT_MAX) ” &&
  “ (index_2 <= INT_MAX) ” &&
  “ (k_2 <= INT_MAX) ” &&
  “ (heightSize <= INT_MAX) ” &&
  “ ((width_2 * currentHeight_2) <= INT_MAX) ” &&
  “ (distanceToMaximum_2 >= INT_MIN) ” &&
  “ (maximumIndex_2 >= INT_MIN) ” &&
  “ (minimumIndex_2 >= INT_MIN) ” &&
  “ (currentHeight_2 >= INT_MIN) ” &&
  “ (index_2 >= INT_MIN) ” &&
  “ (k_2 >= INT_MIN) ” &&
  “ (heightSize >= INT_MIN) ” &&
  “ ((width_2 * currentHeight_2) >= INT_MIN) ” &&
  “ (index_2 > maximumIndex_2) ” &&
  “ (index_2 >= minimumIndex_2) ” &&
  “ ((width_2 * currentHeight_2) > maximumArea_2) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k_2) ” &&
  “ (k_2 < heightSize) ” &&
  “ (index_2 = (Znth k_2 sorted_i (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth k_2 sorted_h (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth index_2 l (0 : Int))) ” &&
  “ ((0 : Int) <= index_2) ” &&
  “ (index_2 < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex_2) ” &&
  “ (minimumIndex_2 <= maximumIndex_2) ” &&
  “ (maximumIndex_2 < heightSize) ” &&
  “ ((0 : Int) <= currentHeight_2) ” &&
  “ (currentHeight_2 <= 10000) ” &&
  “ ((0 : Int) <= distanceToMinimum_2) ” &&
  “ (distanceToMinimum_2 <= 99999) ” &&
  “ ((0 : Int) <= distanceToMaximum_2) ” &&
  “ (distanceToMaximum_2 <= 99999) ” &&
  “ (distanceToMinimum_2 = (index_2 - minimumIndex_2)) ” &&
  “ (distanceToMaximum_2 = (index_2 - maximumIndex_2)) ” &&
  “ (distanceToMinimum_2 <= width_2) ” &&
  “ (distanceToMaximum_2 <= width_2) ” &&
  “ (width_2 = distanceToMinimum_2) ” &&
  “ ((0 : Int) <= width_2) ” &&
  “ (width_2 <= 99999) ” &&
  “ ((0 : Int) <= maximumArea_2) ” &&
  “ (maximumArea_2 <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum_2))
  ** ((( &( "width" ) )) # Int |-> (distanceToMinimum_2))
  ** ((( &( "area" ) )) # Int |-> ((width_2 * currentHeight_2)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "index" ) )) # Int |-> (index_2))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight_2))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex_2))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex_2))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum_2))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width_2 * currentHeight_2)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (“ (distanceToMinimum = distanceToMinimum) ” &&
  “ (maximumArea <= INT_MAX) ” &&
  “ (distanceToMaximum <= INT_MAX) ” &&
  “ (maximumIndex <= INT_MAX) ” &&
  “ (minimumIndex <= INT_MAX) ” &&
  “ (currentHeight <= INT_MAX) ” &&
  “ (index <= INT_MAX) ” &&
  “ (k <= INT_MAX) ” &&
  “ (heightSize <= INT_MAX) ” &&
  “ ((width * currentHeight) <= INT_MAX) ” &&
  “ (maximumArea >= INT_MIN) ” &&
  “ (distanceToMaximum >= INT_MIN) ” &&
  “ (maximumIndex >= INT_MIN) ” &&
  “ (minimumIndex >= INT_MIN) ” &&
  “ (currentHeight >= INT_MIN) ” &&
  “ (index >= INT_MIN) ” &&
  “ (k >= INT_MIN) ” &&
  “ (heightSize >= INT_MIN) ” &&
  “ ((width * currentHeight) >= INT_MIN) ” &&
  “ (index > maximumIndex) ” &&
  “ (index >= minimumIndex) ” &&
  “ ((width * currentHeight) <= maximumArea) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k < heightSize) ” &&
  “ (index = (Znth k sorted_i (0 : Int))) ” &&
  “ (currentHeight = (Znth k sorted_h (0 : Int))) ” &&
  “ (currentHeight = (Znth index l (0 : Int))) ” &&
  “ ((0 : Int) <= index) ” &&
  “ (index < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= currentHeight) ” &&
  “ (currentHeight <= 10000) ” &&
  “ ((0 : Int) <= distanceToMinimum) ” &&
  “ (distanceToMinimum <= 99999) ” &&
  “ ((0 : Int) <= distanceToMaximum) ” &&
  “ (distanceToMaximum <= 99999) ” &&
  “ (distanceToMinimum = (index - minimumIndex)) ” &&
  “ (distanceToMaximum = (index - maximumIndex)) ” &&
  “ (distanceToMinimum <= width) ” &&
  “ (distanceToMaximum <= width) ” &&
  “ (width = distanceToMaximum) ” &&
  “ ((0 : Int) <= width) ” &&
  “ (width <= 99999) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "width" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (EX k_2 : Int, EX index_2 : Int, EX currentHeight_2 : Int, EX minimumIndex_2 : Int, EX maximumIndex_2 : Int, EX distanceToMinimum_2 : Int, EX distanceToMaximum_2 : Int, EX width_2 : Int, EX maximumArea_2 : Int,
  “ (distanceToMinimum_2 = distanceToMinimum_2) ” &&
  “ (maximumArea_2 <= INT_MAX) ” &&
  “ (distanceToMaximum_2 <= INT_MAX) ” &&
  “ (maximumIndex_2 <= INT_MAX) ” &&
  “ (minimumIndex_2 <= INT_MAX) ” &&
  “ (currentHeight_2 <= INT_MAX) ” &&
  “ (index_2 <= INT_MAX) ” &&
  “ (k_2 <= INT_MAX) ” &&
  “ (heightSize <= INT_MAX) ” &&
  “ ((width_2 * currentHeight_2) <= INT_MAX) ” &&
  “ (maximumArea_2 >= INT_MIN) ” &&
  “ (distanceToMaximum_2 >= INT_MIN) ” &&
  “ (maximumIndex_2 >= INT_MIN) ” &&
  “ (minimumIndex_2 >= INT_MIN) ” &&
  “ (currentHeight_2 >= INT_MIN) ” &&
  “ (index_2 >= INT_MIN) ” &&
  “ (k_2 >= INT_MIN) ” &&
  “ (heightSize >= INT_MIN) ” &&
  “ ((width_2 * currentHeight_2) >= INT_MIN) ” &&
  “ (index_2 > maximumIndex_2) ” &&
  “ (index_2 >= minimumIndex_2) ” &&
  “ ((width_2 * currentHeight_2) <= maximumArea_2) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k_2) ” &&
  “ (k_2 < heightSize) ” &&
  “ (index_2 = (Znth k_2 sorted_i (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth k_2 sorted_h (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth index_2 l (0 : Int))) ” &&
  “ ((0 : Int) <= index_2) ” &&
  “ (index_2 < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex_2) ” &&
  “ (minimumIndex_2 <= maximumIndex_2) ” &&
  “ (maximumIndex_2 < heightSize) ” &&
  “ ((0 : Int) <= currentHeight_2) ” &&
  “ (currentHeight_2 <= 10000) ” &&
  “ ((0 : Int) <= distanceToMinimum_2) ” &&
  “ (distanceToMinimum_2 <= 99999) ” &&
  “ ((0 : Int) <= distanceToMaximum_2) ” &&
  “ (distanceToMaximum_2 <= 99999) ” &&
  “ (distanceToMinimum_2 = (index_2 - minimumIndex_2)) ” &&
  “ (distanceToMaximum_2 = (index_2 - maximumIndex_2)) ” &&
  “ (distanceToMinimum_2 <= width_2) ” &&
  “ (distanceToMaximum_2 <= width_2) ” &&
  “ (width_2 = distanceToMinimum_2) ” &&
  “ ((0 : Int) <= width_2) ” &&
  “ (width_2 <= 99999) ” &&
  “ ((0 : Int) <= maximumArea_2) ” &&
  “ (maximumArea_2 <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum_2))
  ** ((( &( "width" ) )) # Int |-> (distanceToMinimum_2))
  ** ((( &( "area" ) )) # Int |-> ((width_2 * currentHeight_2)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "index" ) )) # Int |-> (index_2))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight_2))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex_2))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex_2))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum_2))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea_2))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))

noncomputable def maxAreaNLogN_entail_wit_8_4 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index > maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  (EX k_2 : Int, EX index_2 : Int, EX currentHeight_2 : Int, EX minimumIndex_2 : Int, EX maximumIndex_2 : Int, EX distanceToMinimum_2 : Int, EX distanceToMaximum_2 : Int, EX width_2 : Int, EX maximumArea_2 : Int,
  “ (distanceToMinimum_2 = distanceToMinimum_2) ” &&
  “ (distanceToMaximum_2 <= INT_MAX) ” &&
  “ (maximumIndex_2 <= INT_MAX) ” &&
  “ (minimumIndex_2 <= INT_MAX) ” &&
  “ (currentHeight_2 <= INT_MAX) ” &&
  “ (index_2 <= INT_MAX) ” &&
  “ (k_2 <= INT_MAX) ” &&
  “ (heightSize <= INT_MAX) ” &&
  “ ((width_2 * currentHeight_2) <= INT_MAX) ” &&
  “ (distanceToMaximum_2 >= INT_MIN) ” &&
  “ (maximumIndex_2 >= INT_MIN) ” &&
  “ (minimumIndex_2 >= INT_MIN) ” &&
  “ (currentHeight_2 >= INT_MIN) ” &&
  “ (index_2 >= INT_MIN) ” &&
  “ (k_2 >= INT_MIN) ” &&
  “ (heightSize >= INT_MIN) ” &&
  “ ((width_2 * currentHeight_2) >= INT_MIN) ” &&
  “ (index_2 > maximumIndex_2) ” &&
  “ (index_2 >= minimumIndex_2) ” &&
  “ ((width_2 * currentHeight_2) > maximumArea_2) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k_2) ” &&
  “ (k_2 < heightSize) ” &&
  “ (index_2 = (Znth k_2 sorted_i (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth k_2 sorted_h (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth index_2 l (0 : Int))) ” &&
  “ ((0 : Int) <= index_2) ” &&
  “ (index_2 < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex_2) ” &&
  “ (minimumIndex_2 <= maximumIndex_2) ” &&
  “ (maximumIndex_2 < heightSize) ” &&
  “ ((0 : Int) <= currentHeight_2) ” &&
  “ (currentHeight_2 <= 10000) ” &&
  “ ((0 : Int) <= distanceToMinimum_2) ” &&
  “ (distanceToMinimum_2 <= 99999) ” &&
  “ ((0 : Int) <= distanceToMaximum_2) ” &&
  “ (distanceToMaximum_2 <= 99999) ” &&
  “ (distanceToMinimum_2 = (index_2 - minimumIndex_2)) ” &&
  “ (distanceToMaximum_2 = (index_2 - maximumIndex_2)) ” &&
  “ (distanceToMinimum_2 <= width_2) ” &&
  “ (distanceToMaximum_2 <= width_2) ” &&
  “ (width_2 = distanceToMaximum_2) ” &&
  “ ((0 : Int) <= width_2) ” &&
  “ (width_2 <= 99999) ” &&
  “ ((0 : Int) <= maximumArea_2) ” &&
  “ (maximumArea_2 <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum_2))
  ** ((( &( "width" ) )) # Int |-> (distanceToMinimum_2))
  ** ((( &( "area" ) )) # Int |-> ((width_2 * currentHeight_2)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "index" ) )) # Int |-> (index_2))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight_2))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex_2))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex_2))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum_2))
  ** ((( &( "maximumArea" ) )) # Int |-> ((width_2 * currentHeight_2)))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (EX k_2 : Int, EX index_2 : Int, EX currentHeight_2 : Int, EX minimumIndex_2 : Int, EX maximumIndex_2 : Int, EX distanceToMinimum_2 : Int, EX distanceToMaximum_2 : Int, EX width_2 : Int, EX maximumArea_2 : Int,
  “ (distanceToMinimum_2 = distanceToMinimum_2) ” &&
  “ (maximumArea_2 <= INT_MAX) ” &&
  “ (distanceToMaximum_2 <= INT_MAX) ” &&
  “ (maximumIndex_2 <= INT_MAX) ” &&
  “ (minimumIndex_2 <= INT_MAX) ” &&
  “ (currentHeight_2 <= INT_MAX) ” &&
  “ (index_2 <= INT_MAX) ” &&
  “ (k_2 <= INT_MAX) ” &&
  “ (heightSize <= INT_MAX) ” &&
  “ ((width_2 * currentHeight_2) <= INT_MAX) ” &&
  “ (maximumArea_2 >= INT_MIN) ” &&
  “ (distanceToMaximum_2 >= INT_MIN) ” &&
  “ (maximumIndex_2 >= INT_MIN) ” &&
  “ (minimumIndex_2 >= INT_MIN) ” &&
  “ (currentHeight_2 >= INT_MIN) ” &&
  “ (index_2 >= INT_MIN) ” &&
  “ (k_2 >= INT_MIN) ” &&
  “ (heightSize >= INT_MIN) ” &&
  “ ((width_2 * currentHeight_2) >= INT_MIN) ” &&
  “ (index_2 > maximumIndex_2) ” &&
  “ (index_2 >= minimumIndex_2) ” &&
  “ ((width_2 * currentHeight_2) <= maximumArea_2) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k_2) ” &&
  “ (k_2 < heightSize) ” &&
  “ (index_2 = (Znth k_2 sorted_i (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth k_2 sorted_h (0 : Int))) ” &&
  “ (currentHeight_2 = (Znth index_2 l (0 : Int))) ” &&
  “ ((0 : Int) <= index_2) ” &&
  “ (index_2 < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex_2) ” &&
  “ (minimumIndex_2 <= maximumIndex_2) ” &&
  “ (maximumIndex_2 < heightSize) ” &&
  “ ((0 : Int) <= currentHeight_2) ” &&
  “ (currentHeight_2 <= 10000) ” &&
  “ ((0 : Int) <= distanceToMinimum_2) ” &&
  “ (distanceToMinimum_2 <= 99999) ” &&
  “ ((0 : Int) <= distanceToMaximum_2) ” &&
  “ (distanceToMaximum_2 <= 99999) ” &&
  “ (distanceToMinimum_2 = (index_2 - minimumIndex_2)) ” &&
  “ (distanceToMaximum_2 = (index_2 - maximumIndex_2)) ” &&
  “ (distanceToMinimum_2 <= width_2) ” &&
  “ (distanceToMaximum_2 <= width_2) ” &&
  “ (width_2 = distanceToMaximum_2) ” &&
  “ ((0 : Int) <= width_2) ” &&
  “ (width_2 <= 99999) ” &&
  “ ((0 : Int) <= maximumArea_2) ” &&
  “ (maximumArea_2 <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k_2 minimumIndex_2 maximumIndex_2) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k_2 maximumArea_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum_2))
  ** ((( &( "width" ) )) # Int |-> (distanceToMinimum_2))
  ** ((( &( "area" ) )) # Int |-> ((width_2 * currentHeight_2)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "index" ) )) # Int |-> (index_2))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight_2))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex_2))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex_2))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum_2))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea_2))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))
  ||
  (“ (distanceToMinimum = distanceToMinimum) ” &&
  “ (maximumArea <= INT_MAX) ” &&
  “ (distanceToMaximum <= INT_MAX) ” &&
  “ (maximumIndex <= INT_MAX) ” &&
  “ (minimumIndex <= INT_MAX) ” &&
  “ (currentHeight <= INT_MAX) ” &&
  “ (index <= INT_MAX) ” &&
  “ (k <= INT_MAX) ” &&
  “ (heightSize <= INT_MAX) ” &&
  “ ((width * currentHeight) <= INT_MAX) ” &&
  “ (maximumArea >= INT_MIN) ” &&
  “ (distanceToMaximum >= INT_MIN) ” &&
  “ (maximumIndex >= INT_MIN) ” &&
  “ (minimumIndex >= INT_MIN) ” &&
  “ (currentHeight >= INT_MIN) ” &&
  “ (index >= INT_MIN) ” &&
  “ (k >= INT_MIN) ” &&
  “ (heightSize >= INT_MIN) ” &&
  “ ((width * currentHeight) >= INT_MIN) ” &&
  “ (index > maximumIndex) ” &&
  “ (index >= minimumIndex) ” &&
  “ ((width * currentHeight) <= maximumArea) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k < heightSize) ” &&
  “ (index = (Znth k sorted_i (0 : Int))) ” &&
  “ (currentHeight = (Znth k sorted_h (0 : Int))) ” &&
  “ (currentHeight = (Znth index l (0 : Int))) ” &&
  “ ((0 : Int) <= index) ” &&
  “ (index < heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= currentHeight) ” &&
  “ (currentHeight <= 10000) ” &&
  “ ((0 : Int) <= distanceToMinimum) ” &&
  “ (distanceToMinimum <= 99999) ” &&
  “ ((0 : Int) <= distanceToMaximum) ” &&
  “ (distanceToMaximum <= 99999) ” &&
  “ (distanceToMinimum = (index - minimumIndex)) ” &&
  “ (distanceToMaximum = (index - maximumIndex)) ” &&
  “ (distanceToMinimum <= width) ” &&
  “ (distanceToMaximum <= width) ” &&
  “ (width = distanceToMinimum) ” &&
  “ ((0 : Int) <= width) ” &&
  “ (width <= 99999) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  ((( &( "distanceToMinimum" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "width" ) )) # Int |-> (distanceToMinimum))
  ** ((( &( "area" ) )) # Int |-> ((width * currentHeight)))
  ** ((( &( "height" ) )) # Ptr |-> (height))
  ** ((( &( "heightSize" ) )) # Int |-> (heightSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "index" ) )) # Int |-> (index))
  ** ((( &( "currentHeight" ) )) # Int |-> (currentHeight))
  ** ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** ((( &( "distanceToMaximum" ) )) # Int |-> (distanceToMaximum))
  ** ((( &( "maximumArea" ) )) # Int |-> (maximumArea))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000))

noncomputable def maxAreaNLogN_entail_wit_9_1 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (distanceToMinimum = distanceToMinimum)) (PreH2 : (distanceToMaximum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight) <= INT_MAX)) (PreH10 : (distanceToMaximum >= INT_MIN)) (PreH11 : (maximumIndex >= INT_MIN)) (PreH12 : (minimumIndex >= INT_MIN)) (PreH13 : (currentHeight >= INT_MIN)) (PreH14 : (index >= INT_MIN)) (PreH15 : (k >= INT_MIN)) (PreH16 : (heightSize >= INT_MIN)) (PreH17 : ((width * currentHeight) >= INT_MIN)) (PreH18 : (index > maximumIndex)) (PreH19 : (index >= minimumIndex)) (PreH20 : ((width * currentHeight) > maximumArea)) (PreH21 : (2 <= heightSize)) (PreH22 : (heightSize <= 100000)) (PreH23 : (((@Zlength Int) (l)) = heightSize)) (PreH24 : (1 <= k)) (PreH25 : (k < heightSize)) (PreH26 : (index = (Znth k sorted_i (0 : Int)))) (PreH27 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH28 : (currentHeight = (Znth index l (0 : Int)))) (PreH29 : ((0 : Int) <= index)) (PreH30 : (index < heightSize)) (PreH31 : ((0 : Int) <= minimumIndex)) (PreH32 : (minimumIndex <= maximumIndex)) (PreH33 : (maximumIndex < heightSize)) (PreH34 : ((0 : Int) <= currentHeight)) (PreH35 : (currentHeight <= 10000)) (PreH36 : ((0 : Int) <= distanceToMinimum)) (PreH37 : (distanceToMinimum <= 99999)) (PreH38 : ((0 : Int) <= distanceToMaximum)) (PreH39 : (distanceToMaximum <= 99999)) (PreH40 : (distanceToMinimum = (index - minimumIndex))) (PreH41 : (distanceToMaximum = (index - maximumIndex))) (PreH42 : (distanceToMinimum <= width)) (PreH43 : (distanceToMaximum <= width)) (PreH44 : (width = distanceToMaximum)) (PreH45 : ((0 : Int) <= width)) (PreH46 : (width <= 99999)) (PreH47 : ((0 : Int) <= maximumArea)) (PreH48 : (maximumArea <= 999990000)) (PreH49 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH50 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH51 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= index) ” &&
  “ (index < heightSize) ” &&
  “ ((0 : Int) <= (width * currentHeight)) ” &&
  “ ((width * currentHeight) <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1) minimumIndex index) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1) (width * currentHeight)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (distanceToMaximum <= INT_MAX)) (PreH2 : (maximumIndex <= INT_MAX)) (PreH3 : (minimumIndex <= INT_MAX)) (PreH4 : (currentHeight <= INT_MAX)) (PreH5 : (index <= INT_MAX)) (PreH6 : (k <= INT_MAX)) (PreH7 : (heightSize <= INT_MAX)) (PreH8 : ((width * currentHeight) <= INT_MAX)) (PreH9 : (distanceToMaximum >= INT_MIN)) (PreH10 : (maximumIndex >= INT_MIN)) (PreH11 : (minimumIndex >= INT_MIN)) (PreH12 : (currentHeight >= INT_MIN)) (PreH13 : (index >= INT_MIN)) (PreH14 : (k >= INT_MIN)) (PreH15 : (heightSize >= INT_MIN)) (PreH16 : ((width * currentHeight) >= INT_MIN)) (PreH17 : (index > maximumIndex)) (PreH18 : (index >= minimumIndex)) (PreH19 : ((width * currentHeight) > maximumArea)) (PreH20 : (2 <= heightSize)) (PreH21 : (heightSize <= 100000)) (PreH22 : (((@Zlength Int) (l)) = heightSize)) (PreH23 : (1 <= k)) (PreH24 : (k < heightSize)) (PreH25 : (index = (Znth k sorted_i (0 : Int)))) (PreH26 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH27 : (currentHeight = (Znth index l (0 : Int)))) (PreH28 : ((0 : Int) <= index)) (PreH29 : (index < heightSize)) (PreH30 : ((0 : Int) <= minimumIndex)) (PreH31 : (minimumIndex <= maximumIndex)) (PreH32 : (maximumIndex < heightSize)) (PreH33 : ((0 : Int) <= currentHeight)) (PreH34 : (currentHeight <= 10000)) (PreH35 : ((0 : Int) <= distanceToMinimum)) (PreH36 : (distanceToMinimum <= 99999)) (PreH37 : ((0 : Int) <= distanceToMaximum)) (PreH38 : (distanceToMaximum <= 99999)) (PreH39 : (distanceToMinimum = (index - minimumIndex))) (PreH40 : (distanceToMaximum = (index - maximumIndex))) (PreH41 : (distanceToMinimum <= width)) (PreH42 : (distanceToMaximum <= width)) (PreH43 : (width = distanceToMaximum)) (PreH44 : ((0 : Int) <= width)) (PreH45 : (width <= 99999)) (PreH46 : ((0 : Int) <= maximumArea)) (PreH47 : (maximumArea <= 999990000)) (PreH48 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH49 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH50 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1) (distanceToMaximum * currentHeight)) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex index) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_9_1_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (distanceToMaximum <= INT_MAX)) (PreH2 : (maximumIndex <= INT_MAX)) (PreH3 : (minimumIndex <= INT_MAX)) (PreH4 : (currentHeight <= INT_MAX)) (PreH5 : (index <= INT_MAX)) (PreH6 : (k <= INT_MAX)) (PreH7 : (heightSize <= INT_MAX)) (PreH8 : ((width * currentHeight) <= INT_MAX)) (PreH9 : (distanceToMaximum >= INT_MIN)) (PreH10 : (maximumIndex >= INT_MIN)) (PreH11 : (minimumIndex >= INT_MIN)) (PreH12 : (currentHeight >= INT_MIN)) (PreH13 : (index >= INT_MIN)) (PreH14 : (k >= INT_MIN)) (PreH15 : (heightSize >= INT_MIN)) (PreH16 : ((width * currentHeight) >= INT_MIN)) (PreH17 : (index > maximumIndex)) (PreH18 : (index >= minimumIndex)) (PreH19 : ((width * currentHeight) > maximumArea)) (PreH20 : (2 <= heightSize)) (PreH21 : (heightSize <= 100000)) (PreH22 : (((@Zlength Int) (l)) = heightSize)) (PreH23 : (1 <= k)) (PreH24 : (k < heightSize)) (PreH25 : (index = (Znth k sorted_i (0 : Int)))) (PreH26 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH27 : (currentHeight = (Znth index l (0 : Int)))) (PreH28 : ((0 : Int) <= index)) (PreH29 : (index < heightSize)) (PreH30 : ((0 : Int) <= minimumIndex)) (PreH31 : (minimumIndex <= maximumIndex)) (PreH32 : (maximumIndex < heightSize)) (PreH33 : ((0 : Int) <= currentHeight)) (PreH34 : (currentHeight <= 10000)) (PreH35 : ((0 : Int) <= distanceToMinimum)) (PreH36 : (distanceToMinimum <= 99999)) (PreH37 : ((0 : Int) <= distanceToMaximum)) (PreH38 : (distanceToMaximum <= 99999)) (PreH39 : (distanceToMinimum = (index - minimumIndex))) (PreH40 : (distanceToMaximum = (index - maximumIndex))) (PreH41 : (distanceToMinimum <= width)) (PreH42 : (distanceToMaximum <= width)) (PreH43 : (width = distanceToMaximum)) (PreH44 : ((0 : Int) <= width)) (PreH45 : (width <= 99999)) (PreH46 : ((0 : Int) <= maximumArea)) (PreH47 : (maximumArea <= 999990000)) (PreH48 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH49 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH50 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1) (distanceToMaximum * currentHeight))

noncomputable def maxAreaNLogN_entail_wit_9_1_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (distanceToMaximum <= INT_MAX)) (PreH2 : (maximumIndex <= INT_MAX)) (PreH3 : (minimumIndex <= INT_MAX)) (PreH4 : (currentHeight <= INT_MAX)) (PreH5 : (index <= INT_MAX)) (PreH6 : (k <= INT_MAX)) (PreH7 : (heightSize <= INT_MAX)) (PreH8 : ((width * currentHeight) <= INT_MAX)) (PreH9 : (distanceToMaximum >= INT_MIN)) (PreH10 : (maximumIndex >= INT_MIN)) (PreH11 : (minimumIndex >= INT_MIN)) (PreH12 : (currentHeight >= INT_MIN)) (PreH13 : (index >= INT_MIN)) (PreH14 : (k >= INT_MIN)) (PreH15 : (heightSize >= INT_MIN)) (PreH16 : ((width * currentHeight) >= INT_MIN)) (PreH17 : (index > maximumIndex)) (PreH18 : (index >= minimumIndex)) (PreH19 : ((width * currentHeight) > maximumArea)) (PreH20 : (2 <= heightSize)) (PreH21 : (heightSize <= 100000)) (PreH22 : (((@Zlength Int) (l)) = heightSize)) (PreH23 : (1 <= k)) (PreH24 : (k < heightSize)) (PreH25 : (index = (Znth k sorted_i (0 : Int)))) (PreH26 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH27 : (currentHeight = (Znth index l (0 : Int)))) (PreH28 : ((0 : Int) <= index)) (PreH29 : (index < heightSize)) (PreH30 : ((0 : Int) <= minimumIndex)) (PreH31 : (minimumIndex <= maximumIndex)) (PreH32 : (maximumIndex < heightSize)) (PreH33 : ((0 : Int) <= currentHeight)) (PreH34 : (currentHeight <= 10000)) (PreH35 : ((0 : Int) <= distanceToMinimum)) (PreH36 : (distanceToMinimum <= 99999)) (PreH37 : ((0 : Int) <= distanceToMaximum)) (PreH38 : (distanceToMaximum <= 99999)) (PreH39 : (distanceToMinimum = (index - minimumIndex))) (PreH40 : (distanceToMaximum = (index - maximumIndex))) (PreH41 : (distanceToMinimum <= width)) (PreH42 : (distanceToMaximum <= width)) (PreH43 : (width = distanceToMaximum)) (PreH44 : ((0 : Int) <= width)) (PreH45 : (width <= 99999)) (PreH46 : ((0 : Int) <= maximumArea)) (PreH47 : (maximumArea <= 999990000)) (PreH48 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH49 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH50 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex index)

noncomputable def maxAreaNLogN_entail_wit_9_2 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (distanceToMinimum = distanceToMinimum)) (PreH2 : (distanceToMaximum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight) <= INT_MAX)) (PreH10 : (distanceToMaximum >= INT_MIN)) (PreH11 : (maximumIndex >= INT_MIN)) (PreH12 : (minimumIndex >= INT_MIN)) (PreH13 : (currentHeight >= INT_MIN)) (PreH14 : (index >= INT_MIN)) (PreH15 : (k >= INT_MIN)) (PreH16 : (heightSize >= INT_MIN)) (PreH17 : ((width * currentHeight) >= INT_MIN)) (PreH18 : (index > maximumIndex)) (PreH19 : (index >= minimumIndex)) (PreH20 : ((width * currentHeight) > maximumArea)) (PreH21 : (2 <= heightSize)) (PreH22 : (heightSize <= 100000)) (PreH23 : (((@Zlength Int) (l)) = heightSize)) (PreH24 : (1 <= k)) (PreH25 : (k < heightSize)) (PreH26 : (index = (Znth k sorted_i (0 : Int)))) (PreH27 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH28 : (currentHeight = (Znth index l (0 : Int)))) (PreH29 : ((0 : Int) <= index)) (PreH30 : (index < heightSize)) (PreH31 : ((0 : Int) <= minimumIndex)) (PreH32 : (minimumIndex <= maximumIndex)) (PreH33 : (maximumIndex < heightSize)) (PreH34 : ((0 : Int) <= currentHeight)) (PreH35 : (currentHeight <= 10000)) (PreH36 : ((0 : Int) <= distanceToMinimum)) (PreH37 : (distanceToMinimum <= 99999)) (PreH38 : ((0 : Int) <= distanceToMaximum)) (PreH39 : (distanceToMaximum <= 99999)) (PreH40 : (distanceToMinimum = (index - minimumIndex))) (PreH41 : (distanceToMaximum = (index - maximumIndex))) (PreH42 : (distanceToMinimum <= width)) (PreH43 : (distanceToMaximum <= width)) (PreH44 : (width = distanceToMinimum)) (PreH45 : ((0 : Int) <= width)) (PreH46 : (width <= 99999)) (PreH47 : ((0 : Int) <= maximumArea)) (PreH48 : (maximumArea <= 999990000)) (PreH49 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH50 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH51 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= index) ” &&
  “ (index < heightSize) ” &&
  “ ((0 : Int) <= (width * currentHeight)) ” &&
  “ ((width * currentHeight) <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1) minimumIndex index) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1) (width * currentHeight)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (distanceToMaximum <= INT_MAX)) (PreH2 : (maximumIndex <= INT_MAX)) (PreH3 : (minimumIndex <= INT_MAX)) (PreH4 : (currentHeight <= INT_MAX)) (PreH5 : (index <= INT_MAX)) (PreH6 : (k <= INT_MAX)) (PreH7 : (heightSize <= INT_MAX)) (PreH8 : ((width * currentHeight) <= INT_MAX)) (PreH9 : (distanceToMaximum >= INT_MIN)) (PreH10 : (maximumIndex >= INT_MIN)) (PreH11 : (minimumIndex >= INT_MIN)) (PreH12 : (currentHeight >= INT_MIN)) (PreH13 : (index >= INT_MIN)) (PreH14 : (k >= INT_MIN)) (PreH15 : (heightSize >= INT_MIN)) (PreH16 : ((width * currentHeight) >= INT_MIN)) (PreH17 : (index > maximumIndex)) (PreH18 : (index >= minimumIndex)) (PreH19 : ((width * currentHeight) > maximumArea)) (PreH20 : (2 <= heightSize)) (PreH21 : (heightSize <= 100000)) (PreH22 : (((@Zlength Int) (l)) = heightSize)) (PreH23 : (1 <= k)) (PreH24 : (k < heightSize)) (PreH25 : (index = (Znth k sorted_i (0 : Int)))) (PreH26 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH27 : (currentHeight = (Znth index l (0 : Int)))) (PreH28 : ((0 : Int) <= index)) (PreH29 : (index < heightSize)) (PreH30 : ((0 : Int) <= minimumIndex)) (PreH31 : (minimumIndex <= maximumIndex)) (PreH32 : (maximumIndex < heightSize)) (PreH33 : ((0 : Int) <= currentHeight)) (PreH34 : (currentHeight <= 10000)) (PreH35 : ((0 : Int) <= distanceToMinimum)) (PreH36 : (distanceToMinimum <= 99999)) (PreH37 : ((0 : Int) <= distanceToMaximum)) (PreH38 : (distanceToMaximum <= 99999)) (PreH39 : (distanceToMinimum = (index - minimumIndex))) (PreH40 : (distanceToMaximum = (index - maximumIndex))) (PreH41 : (distanceToMinimum <= width)) (PreH42 : (distanceToMaximum <= width)) (PreH43 : (width = distanceToMinimum)) (PreH44 : ((0 : Int) <= width)) (PreH45 : (width <= 99999)) (PreH46 : ((0 : Int) <= maximumArea)) (PreH47 : (maximumArea <= 999990000)) (PreH48 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH49 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH50 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1) (distanceToMinimum * currentHeight)) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex index) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_9_2_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (distanceToMaximum <= INT_MAX)) (PreH2 : (maximumIndex <= INT_MAX)) (PreH3 : (minimumIndex <= INT_MAX)) (PreH4 : (currentHeight <= INT_MAX)) (PreH5 : (index <= INT_MAX)) (PreH6 : (k <= INT_MAX)) (PreH7 : (heightSize <= INT_MAX)) (PreH8 : ((width * currentHeight) <= INT_MAX)) (PreH9 : (distanceToMaximum >= INT_MIN)) (PreH10 : (maximumIndex >= INT_MIN)) (PreH11 : (minimumIndex >= INT_MIN)) (PreH12 : (currentHeight >= INT_MIN)) (PreH13 : (index >= INT_MIN)) (PreH14 : (k >= INT_MIN)) (PreH15 : (heightSize >= INT_MIN)) (PreH16 : ((width * currentHeight) >= INT_MIN)) (PreH17 : (index > maximumIndex)) (PreH18 : (index >= minimumIndex)) (PreH19 : ((width * currentHeight) > maximumArea)) (PreH20 : (2 <= heightSize)) (PreH21 : (heightSize <= 100000)) (PreH22 : (((@Zlength Int) (l)) = heightSize)) (PreH23 : (1 <= k)) (PreH24 : (k < heightSize)) (PreH25 : (index = (Znth k sorted_i (0 : Int)))) (PreH26 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH27 : (currentHeight = (Znth index l (0 : Int)))) (PreH28 : ((0 : Int) <= index)) (PreH29 : (index < heightSize)) (PreH30 : ((0 : Int) <= minimumIndex)) (PreH31 : (minimumIndex <= maximumIndex)) (PreH32 : (maximumIndex < heightSize)) (PreH33 : ((0 : Int) <= currentHeight)) (PreH34 : (currentHeight <= 10000)) (PreH35 : ((0 : Int) <= distanceToMinimum)) (PreH36 : (distanceToMinimum <= 99999)) (PreH37 : ((0 : Int) <= distanceToMaximum)) (PreH38 : (distanceToMaximum <= 99999)) (PreH39 : (distanceToMinimum = (index - minimumIndex))) (PreH40 : (distanceToMaximum = (index - maximumIndex))) (PreH41 : (distanceToMinimum <= width)) (PreH42 : (distanceToMaximum <= width)) (PreH43 : (width = distanceToMinimum)) (PreH44 : ((0 : Int) <= width)) (PreH45 : (width <= 99999)) (PreH46 : ((0 : Int) <= maximumArea)) (PreH47 : (maximumArea <= 999990000)) (PreH48 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH49 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH50 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1) (distanceToMinimum * currentHeight))

noncomputable def maxAreaNLogN_entail_wit_9_2_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (distanceToMaximum <= INT_MAX)) (PreH2 : (maximumIndex <= INT_MAX)) (PreH3 : (minimumIndex <= INT_MAX)) (PreH4 : (currentHeight <= INT_MAX)) (PreH5 : (index <= INT_MAX)) (PreH6 : (k <= INT_MAX)) (PreH7 : (heightSize <= INT_MAX)) (PreH8 : ((width * currentHeight) <= INT_MAX)) (PreH9 : (distanceToMaximum >= INT_MIN)) (PreH10 : (maximumIndex >= INT_MIN)) (PreH11 : (minimumIndex >= INT_MIN)) (PreH12 : (currentHeight >= INT_MIN)) (PreH13 : (index >= INT_MIN)) (PreH14 : (k >= INT_MIN)) (PreH15 : (heightSize >= INT_MIN)) (PreH16 : ((width * currentHeight) >= INT_MIN)) (PreH17 : (index > maximumIndex)) (PreH18 : (index >= minimumIndex)) (PreH19 : ((width * currentHeight) > maximumArea)) (PreH20 : (2 <= heightSize)) (PreH21 : (heightSize <= 100000)) (PreH22 : (((@Zlength Int) (l)) = heightSize)) (PreH23 : (1 <= k)) (PreH24 : (k < heightSize)) (PreH25 : (index = (Znth k sorted_i (0 : Int)))) (PreH26 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH27 : (currentHeight = (Znth index l (0 : Int)))) (PreH28 : ((0 : Int) <= index)) (PreH29 : (index < heightSize)) (PreH30 : ((0 : Int) <= minimumIndex)) (PreH31 : (minimumIndex <= maximumIndex)) (PreH32 : (maximumIndex < heightSize)) (PreH33 : ((0 : Int) <= currentHeight)) (PreH34 : (currentHeight <= 10000)) (PreH35 : ((0 : Int) <= distanceToMinimum)) (PreH36 : (distanceToMinimum <= 99999)) (PreH37 : ((0 : Int) <= distanceToMaximum)) (PreH38 : (distanceToMaximum <= 99999)) (PreH39 : (distanceToMinimum = (index - minimumIndex))) (PreH40 : (distanceToMaximum = (index - maximumIndex))) (PreH41 : (distanceToMinimum <= width)) (PreH42 : (distanceToMaximum <= width)) (PreH43 : (width = distanceToMinimum)) (PreH44 : ((0 : Int) <= width)) (PreH45 : (width <= 99999)) (PreH46 : ((0 : Int) <= maximumArea)) (PreH47 : (maximumArea <= 999990000)) (PreH48 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH49 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH50 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex index)

noncomputable def maxAreaNLogN_entail_wit_9_3 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (distanceToMinimum = distanceToMinimum)) (PreH2 : (maximumArea <= INT_MAX)) (PreH3 : (distanceToMaximum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight) <= INT_MAX)) (PreH11 : (maximumArea >= INT_MIN)) (PreH12 : (distanceToMaximum >= INT_MIN)) (PreH13 : (maximumIndex >= INT_MIN)) (PreH14 : (minimumIndex >= INT_MIN)) (PreH15 : (currentHeight >= INT_MIN)) (PreH16 : (index >= INT_MIN)) (PreH17 : (k >= INT_MIN)) (PreH18 : (heightSize >= INT_MIN)) (PreH19 : ((width * currentHeight) >= INT_MIN)) (PreH20 : (index > maximumIndex)) (PreH21 : (index >= minimumIndex)) (PreH22 : ((width * currentHeight) <= maximumArea)) (PreH23 : (2 <= heightSize)) (PreH24 : (heightSize <= 100000)) (PreH25 : (((@Zlength Int) (l)) = heightSize)) (PreH26 : (1 <= k)) (PreH27 : (k < heightSize)) (PreH28 : (index = (Znth k sorted_i (0 : Int)))) (PreH29 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH30 : (currentHeight = (Znth index l (0 : Int)))) (PreH31 : ((0 : Int) <= index)) (PreH32 : (index < heightSize)) (PreH33 : ((0 : Int) <= minimumIndex)) (PreH34 : (minimumIndex <= maximumIndex)) (PreH35 : (maximumIndex < heightSize)) (PreH36 : ((0 : Int) <= currentHeight)) (PreH37 : (currentHeight <= 10000)) (PreH38 : ((0 : Int) <= distanceToMinimum)) (PreH39 : (distanceToMinimum <= 99999)) (PreH40 : ((0 : Int) <= distanceToMaximum)) (PreH41 : (distanceToMaximum <= 99999)) (PreH42 : (distanceToMinimum = (index - minimumIndex))) (PreH43 : (distanceToMaximum = (index - maximumIndex))) (PreH44 : (distanceToMinimum <= width)) (PreH45 : (distanceToMaximum <= width)) (PreH46 : (width = distanceToMaximum)) (PreH47 : ((0 : Int) <= width)) (PreH48 : (width <= 99999)) (PreH49 : ((0 : Int) <= maximumArea)) (PreH50 : (maximumArea <= 999990000)) (PreH51 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH52 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH53 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= index) ” &&
  “ (index < heightSize) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1) minimumIndex index) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1) maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (maximumArea <= INT_MAX)) (PreH2 : (distanceToMaximum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight) <= INT_MAX)) (PreH10 : (maximumArea >= INT_MIN)) (PreH11 : (distanceToMaximum >= INT_MIN)) (PreH12 : (maximumIndex >= INT_MIN)) (PreH13 : (minimumIndex >= INT_MIN)) (PreH14 : (currentHeight >= INT_MIN)) (PreH15 : (index >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (heightSize >= INT_MIN)) (PreH18 : ((width * currentHeight) >= INT_MIN)) (PreH19 : (index > maximumIndex)) (PreH20 : (index >= minimumIndex)) (PreH21 : ((width * currentHeight) <= maximumArea)) (PreH22 : (2 <= heightSize)) (PreH23 : (heightSize <= 100000)) (PreH24 : (((@Zlength Int) (l)) = heightSize)) (PreH25 : (1 <= k)) (PreH26 : (k < heightSize)) (PreH27 : (index = (Znth k sorted_i (0 : Int)))) (PreH28 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH29 : (currentHeight = (Znth index l (0 : Int)))) (PreH30 : ((0 : Int) <= index)) (PreH31 : (index < heightSize)) (PreH32 : ((0 : Int) <= minimumIndex)) (PreH33 : (minimumIndex <= maximumIndex)) (PreH34 : (maximumIndex < heightSize)) (PreH35 : ((0 : Int) <= currentHeight)) (PreH36 : (currentHeight <= 10000)) (PreH37 : ((0 : Int) <= distanceToMinimum)) (PreH38 : (distanceToMinimum <= 99999)) (PreH39 : ((0 : Int) <= distanceToMaximum)) (PreH40 : (distanceToMaximum <= 99999)) (PreH41 : (distanceToMinimum = (index - minimumIndex))) (PreH42 : (distanceToMaximum = (index - maximumIndex))) (PreH43 : (distanceToMinimum <= width)) (PreH44 : (distanceToMaximum <= width)) (PreH45 : (width = distanceToMaximum)) (PreH46 : ((0 : Int) <= width)) (PreH47 : (width <= 99999)) (PreH48 : ((0 : Int) <= maximumArea)) (PreH49 : (maximumArea <= 999990000)) (PreH50 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH51 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH52 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1) maximumArea) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex index) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_9_3_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (maximumArea <= INT_MAX)) (PreH2 : (distanceToMaximum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight) <= INT_MAX)) (PreH10 : (maximumArea >= INT_MIN)) (PreH11 : (distanceToMaximum >= INT_MIN)) (PreH12 : (maximumIndex >= INT_MIN)) (PreH13 : (minimumIndex >= INT_MIN)) (PreH14 : (currentHeight >= INT_MIN)) (PreH15 : (index >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (heightSize >= INT_MIN)) (PreH18 : ((width * currentHeight) >= INT_MIN)) (PreH19 : (index > maximumIndex)) (PreH20 : (index >= minimumIndex)) (PreH21 : ((width * currentHeight) <= maximumArea)) (PreH22 : (2 <= heightSize)) (PreH23 : (heightSize <= 100000)) (PreH24 : (((@Zlength Int) (l)) = heightSize)) (PreH25 : (1 <= k)) (PreH26 : (k < heightSize)) (PreH27 : (index = (Znth k sorted_i (0 : Int)))) (PreH28 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH29 : (currentHeight = (Znth index l (0 : Int)))) (PreH30 : ((0 : Int) <= index)) (PreH31 : (index < heightSize)) (PreH32 : ((0 : Int) <= minimumIndex)) (PreH33 : (minimumIndex <= maximumIndex)) (PreH34 : (maximumIndex < heightSize)) (PreH35 : ((0 : Int) <= currentHeight)) (PreH36 : (currentHeight <= 10000)) (PreH37 : ((0 : Int) <= distanceToMinimum)) (PreH38 : (distanceToMinimum <= 99999)) (PreH39 : ((0 : Int) <= distanceToMaximum)) (PreH40 : (distanceToMaximum <= 99999)) (PreH41 : (distanceToMinimum = (index - minimumIndex))) (PreH42 : (distanceToMaximum = (index - maximumIndex))) (PreH43 : (distanceToMinimum <= width)) (PreH44 : (distanceToMaximum <= width)) (PreH45 : (width = distanceToMaximum)) (PreH46 : ((0 : Int) <= width)) (PreH47 : (width <= 99999)) (PreH48 : ((0 : Int) <= maximumArea)) (PreH49 : (maximumArea <= 999990000)) (PreH50 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH51 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH52 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1) maximumArea)

noncomputable def maxAreaNLogN_entail_wit_9_3_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (maximumArea <= INT_MAX)) (PreH2 : (distanceToMaximum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight) <= INT_MAX)) (PreH10 : (maximumArea >= INT_MIN)) (PreH11 : (distanceToMaximum >= INT_MIN)) (PreH12 : (maximumIndex >= INT_MIN)) (PreH13 : (minimumIndex >= INT_MIN)) (PreH14 : (currentHeight >= INT_MIN)) (PreH15 : (index >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (heightSize >= INT_MIN)) (PreH18 : ((width * currentHeight) >= INT_MIN)) (PreH19 : (index > maximumIndex)) (PreH20 : (index >= minimumIndex)) (PreH21 : ((width * currentHeight) <= maximumArea)) (PreH22 : (2 <= heightSize)) (PreH23 : (heightSize <= 100000)) (PreH24 : (((@Zlength Int) (l)) = heightSize)) (PreH25 : (1 <= k)) (PreH26 : (k < heightSize)) (PreH27 : (index = (Znth k sorted_i (0 : Int)))) (PreH28 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH29 : (currentHeight = (Znth index l (0 : Int)))) (PreH30 : ((0 : Int) <= index)) (PreH31 : (index < heightSize)) (PreH32 : ((0 : Int) <= minimumIndex)) (PreH33 : (minimumIndex <= maximumIndex)) (PreH34 : (maximumIndex < heightSize)) (PreH35 : ((0 : Int) <= currentHeight)) (PreH36 : (currentHeight <= 10000)) (PreH37 : ((0 : Int) <= distanceToMinimum)) (PreH38 : (distanceToMinimum <= 99999)) (PreH39 : ((0 : Int) <= distanceToMaximum)) (PreH40 : (distanceToMaximum <= 99999)) (PreH41 : (distanceToMinimum = (index - minimumIndex))) (PreH42 : (distanceToMaximum = (index - maximumIndex))) (PreH43 : (distanceToMinimum <= width)) (PreH44 : (distanceToMaximum <= width)) (PreH45 : (width = distanceToMaximum)) (PreH46 : ((0 : Int) <= width)) (PreH47 : (width <= 99999)) (PreH48 : ((0 : Int) <= maximumArea)) (PreH49 : (maximumArea <= 999990000)) (PreH50 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH51 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH52 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex index)

noncomputable def maxAreaNLogN_entail_wit_9_4 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (distanceToMinimum = distanceToMinimum)) (PreH2 : (maximumArea <= INT_MAX)) (PreH3 : (distanceToMaximum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight) <= INT_MAX)) (PreH11 : (maximumArea >= INT_MIN)) (PreH12 : (distanceToMaximum >= INT_MIN)) (PreH13 : (maximumIndex >= INT_MIN)) (PreH14 : (minimumIndex >= INT_MIN)) (PreH15 : (currentHeight >= INT_MIN)) (PreH16 : (index >= INT_MIN)) (PreH17 : (k >= INT_MIN)) (PreH18 : (heightSize >= INT_MIN)) (PreH19 : ((width * currentHeight) >= INT_MIN)) (PreH20 : (index > maximumIndex)) (PreH21 : (index >= minimumIndex)) (PreH22 : ((width * currentHeight) <= maximumArea)) (PreH23 : (2 <= heightSize)) (PreH24 : (heightSize <= 100000)) (PreH25 : (((@Zlength Int) (l)) = heightSize)) (PreH26 : (1 <= k)) (PreH27 : (k < heightSize)) (PreH28 : (index = (Znth k sorted_i (0 : Int)))) (PreH29 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH30 : (currentHeight = (Znth index l (0 : Int)))) (PreH31 : ((0 : Int) <= index)) (PreH32 : (index < heightSize)) (PreH33 : ((0 : Int) <= minimumIndex)) (PreH34 : (minimumIndex <= maximumIndex)) (PreH35 : (maximumIndex < heightSize)) (PreH36 : ((0 : Int) <= currentHeight)) (PreH37 : (currentHeight <= 10000)) (PreH38 : ((0 : Int) <= distanceToMinimum)) (PreH39 : (distanceToMinimum <= 99999)) (PreH40 : ((0 : Int) <= distanceToMaximum)) (PreH41 : (distanceToMaximum <= 99999)) (PreH42 : (distanceToMinimum = (index - minimumIndex))) (PreH43 : (distanceToMaximum = (index - maximumIndex))) (PreH44 : (distanceToMinimum <= width)) (PreH45 : (distanceToMaximum <= width)) (PreH46 : (width = distanceToMinimum)) (PreH47 : ((0 : Int) <= width)) (PreH48 : (width <= 99999)) (PreH49 : ((0 : Int) <= maximumArea)) (PreH50 : (maximumArea <= 999990000)) (PreH51 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH52 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH53 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= index) ” &&
  “ (index < heightSize) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1) minimumIndex index) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1) maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (maximumArea <= INT_MAX)) (PreH2 : (distanceToMaximum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight) <= INT_MAX)) (PreH10 : (maximumArea >= INT_MIN)) (PreH11 : (distanceToMaximum >= INT_MIN)) (PreH12 : (maximumIndex >= INT_MIN)) (PreH13 : (minimumIndex >= INT_MIN)) (PreH14 : (currentHeight >= INT_MIN)) (PreH15 : (index >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (heightSize >= INT_MIN)) (PreH18 : ((width * currentHeight) >= INT_MIN)) (PreH19 : (index > maximumIndex)) (PreH20 : (index >= minimumIndex)) (PreH21 : ((width * currentHeight) <= maximumArea)) (PreH22 : (2 <= heightSize)) (PreH23 : (heightSize <= 100000)) (PreH24 : (((@Zlength Int) (l)) = heightSize)) (PreH25 : (1 <= k)) (PreH26 : (k < heightSize)) (PreH27 : (index = (Znth k sorted_i (0 : Int)))) (PreH28 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH29 : (currentHeight = (Znth index l (0 : Int)))) (PreH30 : ((0 : Int) <= index)) (PreH31 : (index < heightSize)) (PreH32 : ((0 : Int) <= minimumIndex)) (PreH33 : (minimumIndex <= maximumIndex)) (PreH34 : (maximumIndex < heightSize)) (PreH35 : ((0 : Int) <= currentHeight)) (PreH36 : (currentHeight <= 10000)) (PreH37 : ((0 : Int) <= distanceToMinimum)) (PreH38 : (distanceToMinimum <= 99999)) (PreH39 : ((0 : Int) <= distanceToMaximum)) (PreH40 : (distanceToMaximum <= 99999)) (PreH41 : (distanceToMinimum = (index - minimumIndex))) (PreH42 : (distanceToMaximum = (index - maximumIndex))) (PreH43 : (distanceToMinimum <= width)) (PreH44 : (distanceToMaximum <= width)) (PreH45 : (width = distanceToMinimum)) (PreH46 : ((0 : Int) <= width)) (PreH47 : (width <= 99999)) (PreH48 : ((0 : Int) <= maximumArea)) (PreH49 : (maximumArea <= 999990000)) (PreH50 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH51 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH52 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1) maximumArea) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex index) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_9_4_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (maximumArea <= INT_MAX)) (PreH2 : (distanceToMaximum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight) <= INT_MAX)) (PreH10 : (maximumArea >= INT_MIN)) (PreH11 : (distanceToMaximum >= INT_MIN)) (PreH12 : (maximumIndex >= INT_MIN)) (PreH13 : (minimumIndex >= INT_MIN)) (PreH14 : (currentHeight >= INT_MIN)) (PreH15 : (index >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (heightSize >= INT_MIN)) (PreH18 : ((width * currentHeight) >= INT_MIN)) (PreH19 : (index > maximumIndex)) (PreH20 : (index >= minimumIndex)) (PreH21 : ((width * currentHeight) <= maximumArea)) (PreH22 : (2 <= heightSize)) (PreH23 : (heightSize <= 100000)) (PreH24 : (((@Zlength Int) (l)) = heightSize)) (PreH25 : (1 <= k)) (PreH26 : (k < heightSize)) (PreH27 : (index = (Znth k sorted_i (0 : Int)))) (PreH28 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH29 : (currentHeight = (Znth index l (0 : Int)))) (PreH30 : ((0 : Int) <= index)) (PreH31 : (index < heightSize)) (PreH32 : ((0 : Int) <= minimumIndex)) (PreH33 : (minimumIndex <= maximumIndex)) (PreH34 : (maximumIndex < heightSize)) (PreH35 : ((0 : Int) <= currentHeight)) (PreH36 : (currentHeight <= 10000)) (PreH37 : ((0 : Int) <= distanceToMinimum)) (PreH38 : (distanceToMinimum <= 99999)) (PreH39 : ((0 : Int) <= distanceToMaximum)) (PreH40 : (distanceToMaximum <= 99999)) (PreH41 : (distanceToMinimum = (index - minimumIndex))) (PreH42 : (distanceToMaximum = (index - maximumIndex))) (PreH43 : (distanceToMinimum <= width)) (PreH44 : (distanceToMaximum <= width)) (PreH45 : (width = distanceToMinimum)) (PreH46 : ((0 : Int) <= width)) (PreH47 : (width <= 99999)) (PreH48 : ((0 : Int) <= maximumArea)) (PreH49 : (maximumArea <= 999990000)) (PreH50 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH51 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH52 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1) maximumArea)

noncomputable def maxAreaNLogN_entail_wit_9_4_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (maximumArea <= INT_MAX)) (PreH2 : (distanceToMaximum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight) <= INT_MAX)) (PreH10 : (maximumArea >= INT_MIN)) (PreH11 : (distanceToMaximum >= INT_MIN)) (PreH12 : (maximumIndex >= INT_MIN)) (PreH13 : (minimumIndex >= INT_MIN)) (PreH14 : (currentHeight >= INT_MIN)) (PreH15 : (index >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (heightSize >= INT_MIN)) (PreH18 : ((width * currentHeight) >= INT_MIN)) (PreH19 : (index > maximumIndex)) (PreH20 : (index >= minimumIndex)) (PreH21 : ((width * currentHeight) <= maximumArea)) (PreH22 : (2 <= heightSize)) (PreH23 : (heightSize <= 100000)) (PreH24 : (((@Zlength Int) (l)) = heightSize)) (PreH25 : (1 <= k)) (PreH26 : (k < heightSize)) (PreH27 : (index = (Znth k sorted_i (0 : Int)))) (PreH28 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH29 : (currentHeight = (Znth index l (0 : Int)))) (PreH30 : ((0 : Int) <= index)) (PreH31 : (index < heightSize)) (PreH32 : ((0 : Int) <= minimumIndex)) (PreH33 : (minimumIndex <= maximumIndex)) (PreH34 : (maximumIndex < heightSize)) (PreH35 : ((0 : Int) <= currentHeight)) (PreH36 : (currentHeight <= 10000)) (PreH37 : ((0 : Int) <= distanceToMinimum)) (PreH38 : (distanceToMinimum <= 99999)) (PreH39 : ((0 : Int) <= distanceToMaximum)) (PreH40 : (distanceToMaximum <= 99999)) (PreH41 : (distanceToMinimum = (index - minimumIndex))) (PreH42 : (distanceToMaximum = (index - maximumIndex))) (PreH43 : (distanceToMinimum <= width)) (PreH44 : (distanceToMaximum <= width)) (PreH45 : (width = distanceToMinimum)) (PreH46 : ((0 : Int) <= width)) (PreH47 : (width <= 99999)) (PreH48 : ((0 : Int) <= maximumArea)) (PreH49 : (maximumArea <= 999990000)) (PreH50 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH51 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH52 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex index)

noncomputable def maxAreaNLogN_entail_wit_9_5 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMaximum = distanceToMaximum)) (PreH3 : (distanceToMinimum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight) <= INT_MAX)) (PreH11 : (distanceToMinimum >= INT_MIN)) (PreH12 : (maximumIndex >= INT_MIN)) (PreH13 : (minimumIndex >= INT_MIN)) (PreH14 : (currentHeight >= INT_MIN)) (PreH15 : (index >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (heightSize >= INT_MIN)) (PreH18 : ((width * currentHeight) >= INT_MIN)) (PreH19 : (index < minimumIndex)) (PreH20 : ((width * currentHeight) > maximumArea)) (PreH21 : (2 <= heightSize)) (PreH22 : (heightSize <= 100000)) (PreH23 : (((@Zlength Int) (l)) = heightSize)) (PreH24 : (1 <= k)) (PreH25 : (k < heightSize)) (PreH26 : (index = (Znth k sorted_i (0 : Int)))) (PreH27 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH28 : (currentHeight = (Znth index l (0 : Int)))) (PreH29 : ((0 : Int) <= index)) (PreH30 : (index < heightSize)) (PreH31 : ((0 : Int) <= minimumIndex)) (PreH32 : (minimumIndex <= maximumIndex)) (PreH33 : (maximumIndex < heightSize)) (PreH34 : ((0 : Int) <= currentHeight)) (PreH35 : (currentHeight <= 10000)) (PreH36 : ((0 : Int) <= distanceToMinimum)) (PreH37 : (distanceToMinimum <= 99999)) (PreH38 : ((0 : Int) <= distanceToMaximum)) (PreH39 : (distanceToMaximum <= 99999)) (PreH40 : (distanceToMinimum = (minimumIndex - index))) (PreH41 : (distanceToMaximum = (maximumIndex - index))) (PreH42 : (distanceToMinimum <= width)) (PreH43 : (distanceToMaximum <= width)) (PreH44 : (width = distanceToMaximum)) (PreH45 : ((0 : Int) <= width)) (PreH46 : (width <= 99999)) (PreH47 : ((0 : Int) <= maximumArea)) (PreH48 : (maximumArea <= 999990000)) (PreH49 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH50 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH51 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ ((0 : Int) <= index) ” &&
  “ (index <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (width * currentHeight)) ” &&
  “ ((width * currentHeight) <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1) index maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1) (width * currentHeight)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMinimum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight) <= INT_MAX)) (PreH10 : (distanceToMinimum >= INT_MIN)) (PreH11 : (maximumIndex >= INT_MIN)) (PreH12 : (minimumIndex >= INT_MIN)) (PreH13 : (currentHeight >= INT_MIN)) (PreH14 : (index >= INT_MIN)) (PreH15 : (k >= INT_MIN)) (PreH16 : (heightSize >= INT_MIN)) (PreH17 : ((width * currentHeight) >= INT_MIN)) (PreH18 : (index < minimumIndex)) (PreH19 : ((width * currentHeight) > maximumArea)) (PreH20 : (2 <= heightSize)) (PreH21 : (heightSize <= 100000)) (PreH22 : (((@Zlength Int) (l)) = heightSize)) (PreH23 : (1 <= k)) (PreH24 : (k < heightSize)) (PreH25 : (index = (Znth k sorted_i (0 : Int)))) (PreH26 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH27 : (currentHeight = (Znth index l (0 : Int)))) (PreH28 : ((0 : Int) <= index)) (PreH29 : (index < heightSize)) (PreH30 : ((0 : Int) <= minimumIndex)) (PreH31 : (minimumIndex <= maximumIndex)) (PreH32 : (maximumIndex < heightSize)) (PreH33 : ((0 : Int) <= currentHeight)) (PreH34 : (currentHeight <= 10000)) (PreH35 : ((0 : Int) <= distanceToMinimum)) (PreH36 : (distanceToMinimum <= 99999)) (PreH37 : ((0 : Int) <= distanceToMaximum)) (PreH38 : (distanceToMaximum <= 99999)) (PreH39 : (distanceToMinimum = (minimumIndex - index))) (PreH40 : (distanceToMaximum = (maximumIndex - index))) (PreH41 : (distanceToMinimum <= width)) (PreH42 : (distanceToMaximum <= width)) (PreH43 : (width = distanceToMaximum)) (PreH44 : ((0 : Int) <= width)) (PreH45 : (width <= 99999)) (PreH46 : ((0 : Int) <= maximumArea)) (PreH47 : (maximumArea <= 999990000)) (PreH48 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH49 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH50 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1) (distanceToMaximum * currentHeight)) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1) index maximumIndex) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_9_5_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMinimum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight) <= INT_MAX)) (PreH10 : (distanceToMinimum >= INT_MIN)) (PreH11 : (maximumIndex >= INT_MIN)) (PreH12 : (minimumIndex >= INT_MIN)) (PreH13 : (currentHeight >= INT_MIN)) (PreH14 : (index >= INT_MIN)) (PreH15 : (k >= INT_MIN)) (PreH16 : (heightSize >= INT_MIN)) (PreH17 : ((width * currentHeight) >= INT_MIN)) (PreH18 : (index < minimumIndex)) (PreH19 : ((width * currentHeight) > maximumArea)) (PreH20 : (2 <= heightSize)) (PreH21 : (heightSize <= 100000)) (PreH22 : (((@Zlength Int) (l)) = heightSize)) (PreH23 : (1 <= k)) (PreH24 : (k < heightSize)) (PreH25 : (index = (Znth k sorted_i (0 : Int)))) (PreH26 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH27 : (currentHeight = (Znth index l (0 : Int)))) (PreH28 : ((0 : Int) <= index)) (PreH29 : (index < heightSize)) (PreH30 : ((0 : Int) <= minimumIndex)) (PreH31 : (minimumIndex <= maximumIndex)) (PreH32 : (maximumIndex < heightSize)) (PreH33 : ((0 : Int) <= currentHeight)) (PreH34 : (currentHeight <= 10000)) (PreH35 : ((0 : Int) <= distanceToMinimum)) (PreH36 : (distanceToMinimum <= 99999)) (PreH37 : ((0 : Int) <= distanceToMaximum)) (PreH38 : (distanceToMaximum <= 99999)) (PreH39 : (distanceToMinimum = (minimumIndex - index))) (PreH40 : (distanceToMaximum = (maximumIndex - index))) (PreH41 : (distanceToMinimum <= width)) (PreH42 : (distanceToMaximum <= width)) (PreH43 : (width = distanceToMaximum)) (PreH44 : ((0 : Int) <= width)) (PreH45 : (width <= 99999)) (PreH46 : ((0 : Int) <= maximumArea)) (PreH47 : (maximumArea <= 999990000)) (PreH48 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH49 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH50 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1) (distanceToMaximum * currentHeight))

noncomputable def maxAreaNLogN_entail_wit_9_5_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMinimum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight) <= INT_MAX)) (PreH10 : (distanceToMinimum >= INT_MIN)) (PreH11 : (maximumIndex >= INT_MIN)) (PreH12 : (minimumIndex >= INT_MIN)) (PreH13 : (currentHeight >= INT_MIN)) (PreH14 : (index >= INT_MIN)) (PreH15 : (k >= INT_MIN)) (PreH16 : (heightSize >= INT_MIN)) (PreH17 : ((width * currentHeight) >= INT_MIN)) (PreH18 : (index < minimumIndex)) (PreH19 : ((width * currentHeight) > maximumArea)) (PreH20 : (2 <= heightSize)) (PreH21 : (heightSize <= 100000)) (PreH22 : (((@Zlength Int) (l)) = heightSize)) (PreH23 : (1 <= k)) (PreH24 : (k < heightSize)) (PreH25 : (index = (Znth k sorted_i (0 : Int)))) (PreH26 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH27 : (currentHeight = (Znth index l (0 : Int)))) (PreH28 : ((0 : Int) <= index)) (PreH29 : (index < heightSize)) (PreH30 : ((0 : Int) <= minimumIndex)) (PreH31 : (minimumIndex <= maximumIndex)) (PreH32 : (maximumIndex < heightSize)) (PreH33 : ((0 : Int) <= currentHeight)) (PreH34 : (currentHeight <= 10000)) (PreH35 : ((0 : Int) <= distanceToMinimum)) (PreH36 : (distanceToMinimum <= 99999)) (PreH37 : ((0 : Int) <= distanceToMaximum)) (PreH38 : (distanceToMaximum <= 99999)) (PreH39 : (distanceToMinimum = (minimumIndex - index))) (PreH40 : (distanceToMaximum = (maximumIndex - index))) (PreH41 : (distanceToMinimum <= width)) (PreH42 : (distanceToMaximum <= width)) (PreH43 : (width = distanceToMaximum)) (PreH44 : ((0 : Int) <= width)) (PreH45 : (width <= 99999)) (PreH46 : ((0 : Int) <= maximumArea)) (PreH47 : (maximumArea <= 999990000)) (PreH48 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH49 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH50 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1) index maximumIndex)

noncomputable def maxAreaNLogN_entail_wit_9_6 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMaximum = distanceToMaximum)) (PreH3 : (distanceToMinimum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight) <= INT_MAX)) (PreH11 : (distanceToMinimum >= INT_MIN)) (PreH12 : (maximumIndex >= INT_MIN)) (PreH13 : (minimumIndex >= INT_MIN)) (PreH14 : (currentHeight >= INT_MIN)) (PreH15 : (index >= INT_MIN)) (PreH16 : (k >= INT_MIN)) (PreH17 : (heightSize >= INT_MIN)) (PreH18 : ((width * currentHeight) >= INT_MIN)) (PreH19 : (index < minimumIndex)) (PreH20 : ((width * currentHeight) > maximumArea)) (PreH21 : (2 <= heightSize)) (PreH22 : (heightSize <= 100000)) (PreH23 : (((@Zlength Int) (l)) = heightSize)) (PreH24 : (1 <= k)) (PreH25 : (k < heightSize)) (PreH26 : (index = (Znth k sorted_i (0 : Int)))) (PreH27 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH28 : (currentHeight = (Znth index l (0 : Int)))) (PreH29 : ((0 : Int) <= index)) (PreH30 : (index < heightSize)) (PreH31 : ((0 : Int) <= minimumIndex)) (PreH32 : (minimumIndex <= maximumIndex)) (PreH33 : (maximumIndex < heightSize)) (PreH34 : ((0 : Int) <= currentHeight)) (PreH35 : (currentHeight <= 10000)) (PreH36 : ((0 : Int) <= distanceToMinimum)) (PreH37 : (distanceToMinimum <= 99999)) (PreH38 : ((0 : Int) <= distanceToMaximum)) (PreH39 : (distanceToMaximum <= 99999)) (PreH40 : (distanceToMinimum = (minimumIndex - index))) (PreH41 : (distanceToMaximum = (maximumIndex - index))) (PreH42 : (distanceToMinimum <= width)) (PreH43 : (distanceToMaximum <= width)) (PreH44 : (width = distanceToMinimum)) (PreH45 : ((0 : Int) <= width)) (PreH46 : (width <= 99999)) (PreH47 : ((0 : Int) <= maximumArea)) (PreH48 : (maximumArea <= 999990000)) (PreH49 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH50 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH51 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ ((0 : Int) <= index) ” &&
  “ (index <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (width * currentHeight)) ” &&
  “ ((width * currentHeight) <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1) index maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1) (width * currentHeight)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMinimum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight) <= INT_MAX)) (PreH10 : (distanceToMinimum >= INT_MIN)) (PreH11 : (maximumIndex >= INT_MIN)) (PreH12 : (minimumIndex >= INT_MIN)) (PreH13 : (currentHeight >= INT_MIN)) (PreH14 : (index >= INT_MIN)) (PreH15 : (k >= INT_MIN)) (PreH16 : (heightSize >= INT_MIN)) (PreH17 : ((width * currentHeight) >= INT_MIN)) (PreH18 : (index < minimumIndex)) (PreH19 : ((width * currentHeight) > maximumArea)) (PreH20 : (2 <= heightSize)) (PreH21 : (heightSize <= 100000)) (PreH22 : (((@Zlength Int) (l)) = heightSize)) (PreH23 : (1 <= k)) (PreH24 : (k < heightSize)) (PreH25 : (index = (Znth k sorted_i (0 : Int)))) (PreH26 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH27 : (currentHeight = (Znth index l (0 : Int)))) (PreH28 : ((0 : Int) <= index)) (PreH29 : (index < heightSize)) (PreH30 : ((0 : Int) <= minimumIndex)) (PreH31 : (minimumIndex <= maximumIndex)) (PreH32 : (maximumIndex < heightSize)) (PreH33 : ((0 : Int) <= currentHeight)) (PreH34 : (currentHeight <= 10000)) (PreH35 : ((0 : Int) <= distanceToMinimum)) (PreH36 : (distanceToMinimum <= 99999)) (PreH37 : ((0 : Int) <= distanceToMaximum)) (PreH38 : (distanceToMaximum <= 99999)) (PreH39 : (distanceToMinimum = (minimumIndex - index))) (PreH40 : (distanceToMaximum = (maximumIndex - index))) (PreH41 : (distanceToMinimum <= width)) (PreH42 : (distanceToMaximum <= width)) (PreH43 : (width = distanceToMinimum)) (PreH44 : ((0 : Int) <= width)) (PreH45 : (width <= 99999)) (PreH46 : ((0 : Int) <= maximumArea)) (PreH47 : (maximumArea <= 999990000)) (PreH48 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH49 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH50 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1) (distanceToMinimum * currentHeight)) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1) index maximumIndex) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_9_6_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMinimum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight) <= INT_MAX)) (PreH10 : (distanceToMinimum >= INT_MIN)) (PreH11 : (maximumIndex >= INT_MIN)) (PreH12 : (minimumIndex >= INT_MIN)) (PreH13 : (currentHeight >= INT_MIN)) (PreH14 : (index >= INT_MIN)) (PreH15 : (k >= INT_MIN)) (PreH16 : (heightSize >= INT_MIN)) (PreH17 : ((width * currentHeight) >= INT_MIN)) (PreH18 : (index < minimumIndex)) (PreH19 : ((width * currentHeight) > maximumArea)) (PreH20 : (2 <= heightSize)) (PreH21 : (heightSize <= 100000)) (PreH22 : (((@Zlength Int) (l)) = heightSize)) (PreH23 : (1 <= k)) (PreH24 : (k < heightSize)) (PreH25 : (index = (Znth k sorted_i (0 : Int)))) (PreH26 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH27 : (currentHeight = (Znth index l (0 : Int)))) (PreH28 : ((0 : Int) <= index)) (PreH29 : (index < heightSize)) (PreH30 : ((0 : Int) <= minimumIndex)) (PreH31 : (minimumIndex <= maximumIndex)) (PreH32 : (maximumIndex < heightSize)) (PreH33 : ((0 : Int) <= currentHeight)) (PreH34 : (currentHeight <= 10000)) (PreH35 : ((0 : Int) <= distanceToMinimum)) (PreH36 : (distanceToMinimum <= 99999)) (PreH37 : ((0 : Int) <= distanceToMaximum)) (PreH38 : (distanceToMaximum <= 99999)) (PreH39 : (distanceToMinimum = (minimumIndex - index))) (PreH40 : (distanceToMaximum = (maximumIndex - index))) (PreH41 : (distanceToMinimum <= width)) (PreH42 : (distanceToMaximum <= width)) (PreH43 : (width = distanceToMinimum)) (PreH44 : ((0 : Int) <= width)) (PreH45 : (width <= 99999)) (PreH46 : ((0 : Int) <= maximumArea)) (PreH47 : (maximumArea <= 999990000)) (PreH48 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH49 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH50 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1) (distanceToMinimum * currentHeight))

noncomputable def maxAreaNLogN_entail_wit_9_6_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMinimum <= INT_MAX)) (PreH3 : (maximumIndex <= INT_MAX)) (PreH4 : (minimumIndex <= INT_MAX)) (PreH5 : (currentHeight <= INT_MAX)) (PreH6 : (index <= INT_MAX)) (PreH7 : (k <= INT_MAX)) (PreH8 : (heightSize <= INT_MAX)) (PreH9 : ((width * currentHeight) <= INT_MAX)) (PreH10 : (distanceToMinimum >= INT_MIN)) (PreH11 : (maximumIndex >= INT_MIN)) (PreH12 : (minimumIndex >= INT_MIN)) (PreH13 : (currentHeight >= INT_MIN)) (PreH14 : (index >= INT_MIN)) (PreH15 : (k >= INT_MIN)) (PreH16 : (heightSize >= INT_MIN)) (PreH17 : ((width * currentHeight) >= INT_MIN)) (PreH18 : (index < minimumIndex)) (PreH19 : ((width * currentHeight) > maximumArea)) (PreH20 : (2 <= heightSize)) (PreH21 : (heightSize <= 100000)) (PreH22 : (((@Zlength Int) (l)) = heightSize)) (PreH23 : (1 <= k)) (PreH24 : (k < heightSize)) (PreH25 : (index = (Znth k sorted_i (0 : Int)))) (PreH26 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH27 : (currentHeight = (Znth index l (0 : Int)))) (PreH28 : ((0 : Int) <= index)) (PreH29 : (index < heightSize)) (PreH30 : ((0 : Int) <= minimumIndex)) (PreH31 : (minimumIndex <= maximumIndex)) (PreH32 : (maximumIndex < heightSize)) (PreH33 : ((0 : Int) <= currentHeight)) (PreH34 : (currentHeight <= 10000)) (PreH35 : ((0 : Int) <= distanceToMinimum)) (PreH36 : (distanceToMinimum <= 99999)) (PreH37 : ((0 : Int) <= distanceToMaximum)) (PreH38 : (distanceToMaximum <= 99999)) (PreH39 : (distanceToMinimum = (minimumIndex - index))) (PreH40 : (distanceToMaximum = (maximumIndex - index))) (PreH41 : (distanceToMinimum <= width)) (PreH42 : (distanceToMaximum <= width)) (PreH43 : (width = distanceToMinimum)) (PreH44 : ((0 : Int) <= width)) (PreH45 : (width <= 99999)) (PreH46 : ((0 : Int) <= maximumArea)) (PreH47 : (maximumArea <= 999990000)) (PreH48 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH49 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH50 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1) index maximumIndex)

noncomputable def maxAreaNLogN_entail_wit_9_7 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMaximum = distanceToMaximum)) (PreH3 : (maximumArea <= INT_MAX)) (PreH4 : (distanceToMinimum <= INT_MAX)) (PreH5 : (maximumIndex <= INT_MAX)) (PreH6 : (minimumIndex <= INT_MAX)) (PreH7 : (currentHeight <= INT_MAX)) (PreH8 : (index <= INT_MAX)) (PreH9 : (k <= INT_MAX)) (PreH10 : (heightSize <= INT_MAX)) (PreH11 : ((width * currentHeight) <= INT_MAX)) (PreH12 : (maximumArea >= INT_MIN)) (PreH13 : (distanceToMinimum >= INT_MIN)) (PreH14 : (maximumIndex >= INT_MIN)) (PreH15 : (minimumIndex >= INT_MIN)) (PreH16 : (currentHeight >= INT_MIN)) (PreH17 : (index >= INT_MIN)) (PreH18 : (k >= INT_MIN)) (PreH19 : (heightSize >= INT_MIN)) (PreH20 : ((width * currentHeight) >= INT_MIN)) (PreH21 : (index < minimumIndex)) (PreH22 : ((width * currentHeight) <= maximumArea)) (PreH23 : (2 <= heightSize)) (PreH24 : (heightSize <= 100000)) (PreH25 : (((@Zlength Int) (l)) = heightSize)) (PreH26 : (1 <= k)) (PreH27 : (k < heightSize)) (PreH28 : (index = (Znth k sorted_i (0 : Int)))) (PreH29 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH30 : (currentHeight = (Znth index l (0 : Int)))) (PreH31 : ((0 : Int) <= index)) (PreH32 : (index < heightSize)) (PreH33 : ((0 : Int) <= minimumIndex)) (PreH34 : (minimumIndex <= maximumIndex)) (PreH35 : (maximumIndex < heightSize)) (PreH36 : ((0 : Int) <= currentHeight)) (PreH37 : (currentHeight <= 10000)) (PreH38 : ((0 : Int) <= distanceToMinimum)) (PreH39 : (distanceToMinimum <= 99999)) (PreH40 : ((0 : Int) <= distanceToMaximum)) (PreH41 : (distanceToMaximum <= 99999)) (PreH42 : (distanceToMinimum = (minimumIndex - index))) (PreH43 : (distanceToMaximum = (maximumIndex - index))) (PreH44 : (distanceToMinimum <= width)) (PreH45 : (distanceToMaximum <= width)) (PreH46 : (width = distanceToMaximum)) (PreH47 : ((0 : Int) <= width)) (PreH48 : (width <= 99999)) (PreH49 : ((0 : Int) <= maximumArea)) (PreH50 : (maximumArea <= 999990000)) (PreH51 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH52 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH53 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ ((0 : Int) <= index) ” &&
  “ (index <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1) index maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1) maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (maximumArea <= INT_MAX)) (PreH3 : (distanceToMinimum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight) <= INT_MAX)) (PreH11 : (maximumArea >= INT_MIN)) (PreH12 : (distanceToMinimum >= INT_MIN)) (PreH13 : (maximumIndex >= INT_MIN)) (PreH14 : (minimumIndex >= INT_MIN)) (PreH15 : (currentHeight >= INT_MIN)) (PreH16 : (index >= INT_MIN)) (PreH17 : (k >= INT_MIN)) (PreH18 : (heightSize >= INT_MIN)) (PreH19 : ((width * currentHeight) >= INT_MIN)) (PreH20 : (index < minimumIndex)) (PreH21 : ((width * currentHeight) <= maximumArea)) (PreH22 : (2 <= heightSize)) (PreH23 : (heightSize <= 100000)) (PreH24 : (((@Zlength Int) (l)) = heightSize)) (PreH25 : (1 <= k)) (PreH26 : (k < heightSize)) (PreH27 : (index = (Znth k sorted_i (0 : Int)))) (PreH28 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH29 : (currentHeight = (Znth index l (0 : Int)))) (PreH30 : ((0 : Int) <= index)) (PreH31 : (index < heightSize)) (PreH32 : ((0 : Int) <= minimumIndex)) (PreH33 : (minimumIndex <= maximumIndex)) (PreH34 : (maximumIndex < heightSize)) (PreH35 : ((0 : Int) <= currentHeight)) (PreH36 : (currentHeight <= 10000)) (PreH37 : ((0 : Int) <= distanceToMinimum)) (PreH38 : (distanceToMinimum <= 99999)) (PreH39 : ((0 : Int) <= distanceToMaximum)) (PreH40 : (distanceToMaximum <= 99999)) (PreH41 : (distanceToMinimum = (minimumIndex - index))) (PreH42 : (distanceToMaximum = (maximumIndex - index))) (PreH43 : (distanceToMinimum <= width)) (PreH44 : (distanceToMaximum <= width)) (PreH45 : (width = distanceToMaximum)) (PreH46 : ((0 : Int) <= width)) (PreH47 : (width <= 99999)) (PreH48 : ((0 : Int) <= maximumArea)) (PreH49 : (maximumArea <= 999990000)) (PreH50 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH51 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH52 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1) maximumArea) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1) index maximumIndex) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_9_7_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (maximumArea <= INT_MAX)) (PreH3 : (distanceToMinimum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight) <= INT_MAX)) (PreH11 : (maximumArea >= INT_MIN)) (PreH12 : (distanceToMinimum >= INT_MIN)) (PreH13 : (maximumIndex >= INT_MIN)) (PreH14 : (minimumIndex >= INT_MIN)) (PreH15 : (currentHeight >= INT_MIN)) (PreH16 : (index >= INT_MIN)) (PreH17 : (k >= INT_MIN)) (PreH18 : (heightSize >= INT_MIN)) (PreH19 : ((width * currentHeight) >= INT_MIN)) (PreH20 : (index < minimumIndex)) (PreH21 : ((width * currentHeight) <= maximumArea)) (PreH22 : (2 <= heightSize)) (PreH23 : (heightSize <= 100000)) (PreH24 : (((@Zlength Int) (l)) = heightSize)) (PreH25 : (1 <= k)) (PreH26 : (k < heightSize)) (PreH27 : (index = (Znth k sorted_i (0 : Int)))) (PreH28 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH29 : (currentHeight = (Znth index l (0 : Int)))) (PreH30 : ((0 : Int) <= index)) (PreH31 : (index < heightSize)) (PreH32 : ((0 : Int) <= minimumIndex)) (PreH33 : (minimumIndex <= maximumIndex)) (PreH34 : (maximumIndex < heightSize)) (PreH35 : ((0 : Int) <= currentHeight)) (PreH36 : (currentHeight <= 10000)) (PreH37 : ((0 : Int) <= distanceToMinimum)) (PreH38 : (distanceToMinimum <= 99999)) (PreH39 : ((0 : Int) <= distanceToMaximum)) (PreH40 : (distanceToMaximum <= 99999)) (PreH41 : (distanceToMinimum = (minimumIndex - index))) (PreH42 : (distanceToMaximum = (maximumIndex - index))) (PreH43 : (distanceToMinimum <= width)) (PreH44 : (distanceToMaximum <= width)) (PreH45 : (width = distanceToMaximum)) (PreH46 : ((0 : Int) <= width)) (PreH47 : (width <= 99999)) (PreH48 : ((0 : Int) <= maximumArea)) (PreH49 : (maximumArea <= 999990000)) (PreH50 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH51 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH52 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1) maximumArea)

noncomputable def maxAreaNLogN_entail_wit_9_7_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (maximumArea <= INT_MAX)) (PreH3 : (distanceToMinimum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight) <= INT_MAX)) (PreH11 : (maximumArea >= INT_MIN)) (PreH12 : (distanceToMinimum >= INT_MIN)) (PreH13 : (maximumIndex >= INT_MIN)) (PreH14 : (minimumIndex >= INT_MIN)) (PreH15 : (currentHeight >= INT_MIN)) (PreH16 : (index >= INT_MIN)) (PreH17 : (k >= INT_MIN)) (PreH18 : (heightSize >= INT_MIN)) (PreH19 : ((width * currentHeight) >= INT_MIN)) (PreH20 : (index < minimumIndex)) (PreH21 : ((width * currentHeight) <= maximumArea)) (PreH22 : (2 <= heightSize)) (PreH23 : (heightSize <= 100000)) (PreH24 : (((@Zlength Int) (l)) = heightSize)) (PreH25 : (1 <= k)) (PreH26 : (k < heightSize)) (PreH27 : (index = (Znth k sorted_i (0 : Int)))) (PreH28 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH29 : (currentHeight = (Znth index l (0 : Int)))) (PreH30 : ((0 : Int) <= index)) (PreH31 : (index < heightSize)) (PreH32 : ((0 : Int) <= minimumIndex)) (PreH33 : (minimumIndex <= maximumIndex)) (PreH34 : (maximumIndex < heightSize)) (PreH35 : ((0 : Int) <= currentHeight)) (PreH36 : (currentHeight <= 10000)) (PreH37 : ((0 : Int) <= distanceToMinimum)) (PreH38 : (distanceToMinimum <= 99999)) (PreH39 : ((0 : Int) <= distanceToMaximum)) (PreH40 : (distanceToMaximum <= 99999)) (PreH41 : (distanceToMinimum = (minimumIndex - index))) (PreH42 : (distanceToMaximum = (maximumIndex - index))) (PreH43 : (distanceToMinimum <= width)) (PreH44 : (distanceToMaximum <= width)) (PreH45 : (width = distanceToMaximum)) (PreH46 : ((0 : Int) <= width)) (PreH47 : (width <= 99999)) (PreH48 : ((0 : Int) <= maximumArea)) (PreH49 : (maximumArea <= 999990000)) (PreH50 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH51 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH52 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1) index maximumIndex)

noncomputable def maxAreaNLogN_entail_wit_9_8 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (distanceToMaximum = distanceToMaximum)) (PreH3 : (maximumArea <= INT_MAX)) (PreH4 : (distanceToMinimum <= INT_MAX)) (PreH5 : (maximumIndex <= INT_MAX)) (PreH6 : (minimumIndex <= INT_MAX)) (PreH7 : (currentHeight <= INT_MAX)) (PreH8 : (index <= INT_MAX)) (PreH9 : (k <= INT_MAX)) (PreH10 : (heightSize <= INT_MAX)) (PreH11 : ((width * currentHeight) <= INT_MAX)) (PreH12 : (maximumArea >= INT_MIN)) (PreH13 : (distanceToMinimum >= INT_MIN)) (PreH14 : (maximumIndex >= INT_MIN)) (PreH15 : (minimumIndex >= INT_MIN)) (PreH16 : (currentHeight >= INT_MIN)) (PreH17 : (index >= INT_MIN)) (PreH18 : (k >= INT_MIN)) (PreH19 : (heightSize >= INT_MIN)) (PreH20 : ((width * currentHeight) >= INT_MIN)) (PreH21 : (index < minimumIndex)) (PreH22 : ((width * currentHeight) <= maximumArea)) (PreH23 : (2 <= heightSize)) (PreH24 : (heightSize <= 100000)) (PreH25 : (((@Zlength Int) (l)) = heightSize)) (PreH26 : (1 <= k)) (PreH27 : (k < heightSize)) (PreH28 : (index = (Znth k sorted_i (0 : Int)))) (PreH29 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH30 : (currentHeight = (Znth index l (0 : Int)))) (PreH31 : ((0 : Int) <= index)) (PreH32 : (index < heightSize)) (PreH33 : ((0 : Int) <= minimumIndex)) (PreH34 : (minimumIndex <= maximumIndex)) (PreH35 : (maximumIndex < heightSize)) (PreH36 : ((0 : Int) <= currentHeight)) (PreH37 : (currentHeight <= 10000)) (PreH38 : ((0 : Int) <= distanceToMinimum)) (PreH39 : (distanceToMinimum <= 99999)) (PreH40 : ((0 : Int) <= distanceToMaximum)) (PreH41 : (distanceToMaximum <= 99999)) (PreH42 : (distanceToMinimum = (minimumIndex - index))) (PreH43 : (distanceToMaximum = (maximumIndex - index))) (PreH44 : (distanceToMinimum <= width)) (PreH45 : (distanceToMaximum <= width)) (PreH46 : (width = distanceToMinimum)) (PreH47 : ((0 : Int) <= width)) (PreH48 : (width <= 99999)) (PreH49 : ((0 : Int) <= maximumArea)) (PreH50 : (maximumArea <= 999990000)) (PreH51 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH52 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH53 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ ((0 : Int) <= index) ” &&
  “ (index <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1) index maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1) maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (maximumArea <= INT_MAX)) (PreH3 : (distanceToMinimum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight) <= INT_MAX)) (PreH11 : (maximumArea >= INT_MIN)) (PreH12 : (distanceToMinimum >= INT_MIN)) (PreH13 : (maximumIndex >= INT_MIN)) (PreH14 : (minimumIndex >= INT_MIN)) (PreH15 : (currentHeight >= INT_MIN)) (PreH16 : (index >= INT_MIN)) (PreH17 : (k >= INT_MIN)) (PreH18 : (heightSize >= INT_MIN)) (PreH19 : ((width * currentHeight) >= INT_MIN)) (PreH20 : (index < minimumIndex)) (PreH21 : ((width * currentHeight) <= maximumArea)) (PreH22 : (2 <= heightSize)) (PreH23 : (heightSize <= 100000)) (PreH24 : (((@Zlength Int) (l)) = heightSize)) (PreH25 : (1 <= k)) (PreH26 : (k < heightSize)) (PreH27 : (index = (Znth k sorted_i (0 : Int)))) (PreH28 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH29 : (currentHeight = (Znth index l (0 : Int)))) (PreH30 : ((0 : Int) <= index)) (PreH31 : (index < heightSize)) (PreH32 : ((0 : Int) <= minimumIndex)) (PreH33 : (minimumIndex <= maximumIndex)) (PreH34 : (maximumIndex < heightSize)) (PreH35 : ((0 : Int) <= currentHeight)) (PreH36 : (currentHeight <= 10000)) (PreH37 : ((0 : Int) <= distanceToMinimum)) (PreH38 : (distanceToMinimum <= 99999)) (PreH39 : ((0 : Int) <= distanceToMaximum)) (PreH40 : (distanceToMaximum <= 99999)) (PreH41 : (distanceToMinimum = (minimumIndex - index))) (PreH42 : (distanceToMaximum = (maximumIndex - index))) (PreH43 : (distanceToMinimum <= width)) (PreH44 : (distanceToMaximum <= width)) (PreH45 : (width = distanceToMinimum)) (PreH46 : ((0 : Int) <= width)) (PreH47 : (width <= 99999)) (PreH48 : ((0 : Int) <= maximumArea)) (PreH49 : (maximumArea <= 999990000)) (PreH50 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH51 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH52 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1) maximumArea) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1) index maximumIndex) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_9_8_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (maximumArea <= INT_MAX)) (PreH3 : (distanceToMinimum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight) <= INT_MAX)) (PreH11 : (maximumArea >= INT_MIN)) (PreH12 : (distanceToMinimum >= INT_MIN)) (PreH13 : (maximumIndex >= INT_MIN)) (PreH14 : (minimumIndex >= INT_MIN)) (PreH15 : (currentHeight >= INT_MIN)) (PreH16 : (index >= INT_MIN)) (PreH17 : (k >= INT_MIN)) (PreH18 : (heightSize >= INT_MIN)) (PreH19 : ((width * currentHeight) >= INT_MIN)) (PreH20 : (index < minimumIndex)) (PreH21 : ((width * currentHeight) <= maximumArea)) (PreH22 : (2 <= heightSize)) (PreH23 : (heightSize <= 100000)) (PreH24 : (((@Zlength Int) (l)) = heightSize)) (PreH25 : (1 <= k)) (PreH26 : (k < heightSize)) (PreH27 : (index = (Znth k sorted_i (0 : Int)))) (PreH28 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH29 : (currentHeight = (Znth index l (0 : Int)))) (PreH30 : ((0 : Int) <= index)) (PreH31 : (index < heightSize)) (PreH32 : ((0 : Int) <= minimumIndex)) (PreH33 : (minimumIndex <= maximumIndex)) (PreH34 : (maximumIndex < heightSize)) (PreH35 : ((0 : Int) <= currentHeight)) (PreH36 : (currentHeight <= 10000)) (PreH37 : ((0 : Int) <= distanceToMinimum)) (PreH38 : (distanceToMinimum <= 99999)) (PreH39 : ((0 : Int) <= distanceToMaximum)) (PreH40 : (distanceToMaximum <= 99999)) (PreH41 : (distanceToMinimum = (minimumIndex - index))) (PreH42 : (distanceToMaximum = (maximumIndex - index))) (PreH43 : (distanceToMinimum <= width)) (PreH44 : (distanceToMaximum <= width)) (PreH45 : (width = distanceToMinimum)) (PreH46 : ((0 : Int) <= width)) (PreH47 : (width <= 99999)) (PreH48 : ((0 : Int) <= maximumArea)) (PreH49 : (maximumArea <= 999990000)) (PreH50 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH51 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH52 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1) maximumArea)

noncomputable def maxAreaNLogN_entail_wit_9_8_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (maximumArea <= INT_MAX)) (PreH3 : (distanceToMinimum <= INT_MAX)) (PreH4 : (maximumIndex <= INT_MAX)) (PreH5 : (minimumIndex <= INT_MAX)) (PreH6 : (currentHeight <= INT_MAX)) (PreH7 : (index <= INT_MAX)) (PreH8 : (k <= INT_MAX)) (PreH9 : (heightSize <= INT_MAX)) (PreH10 : ((width * currentHeight) <= INT_MAX)) (PreH11 : (maximumArea >= INT_MIN)) (PreH12 : (distanceToMinimum >= INT_MIN)) (PreH13 : (maximumIndex >= INT_MIN)) (PreH14 : (minimumIndex >= INT_MIN)) (PreH15 : (currentHeight >= INT_MIN)) (PreH16 : (index >= INT_MIN)) (PreH17 : (k >= INT_MIN)) (PreH18 : (heightSize >= INT_MIN)) (PreH19 : ((width * currentHeight) >= INT_MIN)) (PreH20 : (index < minimumIndex)) (PreH21 : ((width * currentHeight) <= maximumArea)) (PreH22 : (2 <= heightSize)) (PreH23 : (heightSize <= 100000)) (PreH24 : (((@Zlength Int) (l)) = heightSize)) (PreH25 : (1 <= k)) (PreH26 : (k < heightSize)) (PreH27 : (index = (Znth k sorted_i (0 : Int)))) (PreH28 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH29 : (currentHeight = (Znth index l (0 : Int)))) (PreH30 : ((0 : Int) <= index)) (PreH31 : (index < heightSize)) (PreH32 : ((0 : Int) <= minimumIndex)) (PreH33 : (minimumIndex <= maximumIndex)) (PreH34 : (maximumIndex < heightSize)) (PreH35 : ((0 : Int) <= currentHeight)) (PreH36 : (currentHeight <= 10000)) (PreH37 : ((0 : Int) <= distanceToMinimum)) (PreH38 : (distanceToMinimum <= 99999)) (PreH39 : ((0 : Int) <= distanceToMaximum)) (PreH40 : (distanceToMaximum <= 99999)) (PreH41 : (distanceToMinimum = (minimumIndex - index))) (PreH42 : (distanceToMaximum = (maximumIndex - index))) (PreH43 : (distanceToMinimum <= width)) (PreH44 : (distanceToMaximum <= width)) (PreH45 : (width = distanceToMinimum)) (PreH46 : ((0 : Int) <= width)) (PreH47 : (width <= 99999)) (PreH48 : ((0 : Int) <= maximumArea)) (PreH49 : (maximumArea <= 999990000)) (PreH50 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH51 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH52 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1) index maximumIndex)

noncomputable def maxAreaNLogN_entail_wit_9_9 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (width * currentHeight)) ” &&
  “ ((width * currentHeight) <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1) minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1) (width * currentHeight)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1) (distanceToMaximum * currentHeight)) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_9_9_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1) (distanceToMaximum * currentHeight))

noncomputable def maxAreaNLogN_entail_wit_9_9_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex)

noncomputable def maxAreaNLogN_entail_wit_9_10 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (width * currentHeight)) ” &&
  “ ((width * currentHeight) <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1) minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1) (width * currentHeight)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1) (distanceToMinimum * currentHeight)) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_9_10_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1) (distanceToMinimum * currentHeight))

noncomputable def maxAreaNLogN_entail_wit_9_10_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex)

noncomputable def maxAreaNLogN_entail_wit_9_11 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (width * currentHeight)) ” &&
  “ ((width * currentHeight) <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1) minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1) (width * currentHeight)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1) (distanceToMaximum * currentHeight)) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_9_11_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1) (distanceToMaximum * currentHeight))

noncomputable def maxAreaNLogN_entail_wit_9_11_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex)

noncomputable def maxAreaNLogN_entail_wit_9_12 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (width * currentHeight)) ” &&
  “ ((width * currentHeight) <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1) minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1) (width * currentHeight)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1) (distanceToMinimum * currentHeight)) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_9_12_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1) (distanceToMinimum * currentHeight))

noncomputable def maxAreaNLogN_entail_wit_9_12_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex)

noncomputable def maxAreaNLogN_entail_wit_9_13 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (width * currentHeight)) ” &&
  “ ((width * currentHeight) <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1) minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1) (width * currentHeight)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1) (distanceToMaximum * currentHeight)) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_9_13_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1) (distanceToMaximum * currentHeight))

noncomputable def maxAreaNLogN_entail_wit_9_13_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex)

noncomputable def maxAreaNLogN_entail_wit_9_14 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (width * currentHeight)) ” &&
  “ ((width * currentHeight) <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1) minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1) (width * currentHeight)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1) (distanceToMinimum * currentHeight)) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_9_14_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1) (distanceToMinimum * currentHeight))

noncomputable def maxAreaNLogN_entail_wit_9_14_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex)

noncomputable def maxAreaNLogN_entail_wit_9_15 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (width * currentHeight)) ” &&
  “ ((width * currentHeight) <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1) minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1) (width * currentHeight)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1) (distanceToMaximum * currentHeight)) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_9_15_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1) (distanceToMaximum * currentHeight))

noncomputable def maxAreaNLogN_entail_wit_9_15_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex)

noncomputable def maxAreaNLogN_entail_wit_9_16 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= (width * currentHeight)) ” &&
  “ ((width * currentHeight) <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1) minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1) (width * currentHeight)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1) (distanceToMinimum * currentHeight)) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_9_16_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1) (distanceToMinimum * currentHeight))

noncomputable def maxAreaNLogN_entail_wit_9_16_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) > maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex)

noncomputable def maxAreaNLogN_entail_wit_9_17 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1) minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1) maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1) maximumArea) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_9_17_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1) maximumArea)

noncomputable def maxAreaNLogN_entail_wit_9_17_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex)

noncomputable def maxAreaNLogN_entail_wit_9_18 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1) minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1) maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1) maximumArea) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_9_18_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1) maximumArea)

noncomputable def maxAreaNLogN_entail_wit_9_18_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex)

noncomputable def maxAreaNLogN_entail_wit_9_19 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1) minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1) maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1) maximumArea) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_9_19_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1) maximumArea)

noncomputable def maxAreaNLogN_entail_wit_9_19_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex)

noncomputable def maxAreaNLogN_entail_wit_9_20 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1) minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1) maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1) maximumArea) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_9_20_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1) maximumArea)

noncomputable def maxAreaNLogN_entail_wit_9_20_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (minimumIndex - index))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex)

noncomputable def maxAreaNLogN_entail_wit_9_21 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1) minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1) maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1) maximumArea) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_9_21_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1) maximumArea)

noncomputable def maxAreaNLogN_entail_wit_9_21_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex)

noncomputable def maxAreaNLogN_entail_wit_9_22 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1) minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1) maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1) maximumArea) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_9_22_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1) maximumArea)

noncomputable def maxAreaNLogN_entail_wit_9_22_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (maximumIndex - index))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex)

noncomputable def maxAreaNLogN_entail_wit_9_23 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1) minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1) maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1) maximumArea) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_9_23_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1) maximumArea)

noncomputable def maxAreaNLogN_entail_wit_9_23_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMaximum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex)

noncomputable def maxAreaNLogN_entail_wit_9_24 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  EX sorted_h_2 : (List Int), EX sorted_i_2 : (List Int), EX buffer_h_2 : (List Int), EX buffer_i_2 : (List Int),
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h_2 sorted_i_2) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i_2 (k + 1) minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i_2 (k + 1) maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h_2)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i_2)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h_2)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i_2)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (ProcessedContainerMaximumNLogN l sorted_i (k + 1) maximumArea) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex) ”
  &&  emp
)

noncomputable def maxAreaNLogN_entail_wit_9_24_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedContainerMaximumNLogN l sorted_i (k + 1) maximumArea)

noncomputable def maxAreaNLogN_entail_wit_9_24_split_goal_2 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (k : Int) (index : Int) (currentHeight : Int) (minimumIndex : Int) (maximumIndex : Int) (distanceToMinimum : Int) (distanceToMaximum : Int) (width : Int) (maximumArea : Int) ,
forall (PreH1 : (index <= maximumIndex)) (PreH2 : (index >= minimumIndex)) (PreH3 : ((width * currentHeight) <= maximumArea)) (PreH4 : (2 <= heightSize)) (PreH5 : (heightSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = heightSize)) (PreH7 : (1 <= k)) (PreH8 : (k < heightSize)) (PreH9 : (index = (Znth k sorted_i (0 : Int)))) (PreH10 : (currentHeight = (Znth k sorted_h (0 : Int)))) (PreH11 : (currentHeight = (Znth index l (0 : Int)))) (PreH12 : ((0 : Int) <= index)) (PreH13 : (index < heightSize)) (PreH14 : ((0 : Int) <= minimumIndex)) (PreH15 : (minimumIndex <= maximumIndex)) (PreH16 : (maximumIndex < heightSize)) (PreH17 : ((0 : Int) <= currentHeight)) (PreH18 : (currentHeight <= 10000)) (PreH19 : ((0 : Int) <= distanceToMinimum)) (PreH20 : (distanceToMinimum <= 99999)) (PreH21 : ((0 : Int) <= distanceToMaximum)) (PreH22 : (distanceToMaximum <= 99999)) (PreH23 : (distanceToMinimum = (index - minimumIndex))) (PreH24 : (distanceToMaximum = (index - maximumIndex))) (PreH25 : (distanceToMinimum <= width)) (PreH26 : (distanceToMaximum <= width)) (PreH27 : (width = distanceToMinimum)) (PreH28 : ((0 : Int) <= width)) (PreH29 : (width <= 99999)) (PreH30 : ((0 : Int) <= maximumArea)) (PreH31 : (maximumArea <= 999990000)) (PreH32 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH33 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH34 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (ProcessedIndexEndpointsNLogN sorted_i (k + 1) minimumIndex maximumIndex)

noncomputable def maxAreaNLogN_entail_wit_10 : Prop :=
  (
forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (k >= heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : ((0 : Int) <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : ((0 : Int) <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "minimumIndex" ) )) # Int |-> (minimumIndex))
  ** ((( &( "maximumIndex" ) )) # Int |-> (maximumIndex))
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ (MaximumContainerArea l maximumArea) ”
  &&  (intArray.full height heightSize l)
  ** (intArray.undef_full ( &( "workHeight" ) ) 100000)
  ** (intArray.undef_full ( &( "workIndex" ) ) 100000)
  ** (intArray.undef_full ( &( "bufferHeight" ) ) 100000)
  ** (intArray.undef_full ( &( "bufferIndex" ) ) 100000)
  ** ((( &( "minimumIndex" ) )) # Int |->_)
  ** ((( &( "maximumIndex" ) )) # Int |->_)
) ∨
(
forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (k >= heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : ((0 : Int) <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : ((0 : Int) <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ (MaximumContainerArea l maximumArea) ”
  &&  (intArray.undef_full ( &( "workHeight" ) ) 100000)
  ** (intArray.undef_full ( &( "workIndex" ) ) 100000)
  ** (intArray.undef_full ( &( "bufferHeight" ) ) 100000)
  ** (intArray.undef_full ( &( "bufferIndex" ) ) 100000)
)

noncomputable def maxAreaNLogN_entail_wit_10_split_goal_1 : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (k >= heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : ((0 : Int) <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : ((0 : Int) <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ (MaximumContainerArea l maximumArea) ”

noncomputable def maxAreaNLogN_entail_wit_10_split_goal_spatial : Prop :=
  forall (l : (List Int)) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (k >= heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : ((0 : Int) <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : ((0 : Int) <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  (intArray.undef_full ( &( "workHeight" ) ) 100000)
  ** (intArray.undef_full ( &( "workIndex" ) ) 100000)
  ** (intArray.undef_full ( &( "bufferHeight" ) ) 100000)
  ** (intArray.undef_full ( &( "bufferIndex" ) ) 100000)

noncomputable def maxAreaNLogN_return_wit_1 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (maximumArea : Int) ,
forall (PreH1 : (MaximumContainerArea l maximumArea)) ,
  (intArray.full height heightSize l)
|--
  “ (MaximumContainerArea l maximumArea) ”
  &&  (intArray.full height heightSize l)

noncomputable def maxAreaNLogN_partial_solve_wit_1 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Int) (work_h)) = k)) (PreH8 : (((@Zlength Int) (work_i)) = k)) (PreH9 : (((@Zlength Int) (buffer_h)) = k)) (PreH10 : (((@Zlength Int) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k)) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) k work_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) k work_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) k buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) k buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ (k < heightSize) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= heightSize) ” &&
  “ (((@Zlength Int) (work_h)) = k) ” &&
  “ (((@Zlength Int) (work_i)) = k) ” &&
  “ (((@Zlength Int) (buffer_h)) = k) ” &&
  “ (((@Zlength Int) (buffer_i)) = k) ” &&
  “ (WorkspacePrefixNLogN l work_h work_i k) ” &&
  “ (WorkspacePrefixNLogN l buffer_h buffer_i k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((height + (k * sizeof(INT)))) # Int |-> ((Znth k l (0 : Int))))
  ** (intArray.missing_i height k (0 : Int) heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) k work_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) k work_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) k buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) k buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)

noncomputable def maxAreaNLogN_partial_solve_wit_2 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Int) (work_h)) = k)) (PreH8 : (((@Zlength Int) (work_i)) = k)) (PreH9 : (((@Zlength Int) (buffer_h)) = k)) (PreH10 : (((@Zlength Int) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k)) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) k work_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) k work_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) k buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) k buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ (k < heightSize) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= heightSize) ” &&
  “ (((@Zlength Int) (work_h)) = k) ” &&
  “ (((@Zlength Int) (work_i)) = k) ” &&
  “ (((@Zlength Int) (buffer_h)) = k) ” &&
  “ (((@Zlength Int) (buffer_i)) = k) ” &&
  “ (WorkspacePrefixNLogN l work_h work_i k) ” &&
  “ (WorkspacePrefixNLogN l buffer_h buffer_i k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((( &( "workHeight" ) ) + (k * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "workHeight" ) ) (k + 1) heightSize)
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) k work_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) k work_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) k buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) k buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)

noncomputable def maxAreaNLogN_partial_solve_wit_3 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Int) (work_h)) = k)) (PreH8 : (((@Zlength Int) (work_i)) = k)) (PreH9 : (((@Zlength Int) (buffer_h)) = k)) (PreH10 : (((@Zlength Int) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k)) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full ( &( "workHeight" ) ) (k + 1) (work_h ++ ((Znth k l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "workHeight" ) ) (k + 1) heightSize)
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) k work_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) k buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) k buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ (k < heightSize) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= heightSize) ” &&
  “ (((@Zlength Int) (work_h)) = k) ” &&
  “ (((@Zlength Int) (work_i)) = k) ” &&
  “ (((@Zlength Int) (buffer_h)) = k) ” &&
  “ (((@Zlength Int) (buffer_i)) = k) ” &&
  “ (WorkspacePrefixNLogN l work_h work_i k) ” &&
  “ (WorkspacePrefixNLogN l buffer_h buffer_i k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((( &( "workIndex" ) ) + (k * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "workIndex" ) ) (k + 1) heightSize)
  ** (intArray.full ( &( "workHeight" ) ) (k + 1) (work_h ++ ((Znth k l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "workHeight" ) ) (k + 1) heightSize)
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) k work_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) k buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) k buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)

noncomputable def maxAreaNLogN_partial_solve_wit_4 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Int) (work_h)) = k)) (PreH8 : (((@Zlength Int) (work_i)) = k)) (PreH9 : (((@Zlength Int) (buffer_h)) = k)) (PreH10 : (((@Zlength Int) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k)) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full ( &( "workIndex" ) ) (k + 1) (work_i ++ (k :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "workIndex" ) ) (k + 1) heightSize)
  ** (intArray.full ( &( "workHeight" ) ) (k + 1) (work_h ++ ((Znth k l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "workHeight" ) ) (k + 1) heightSize)
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) k buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) k buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ (k < heightSize) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= heightSize) ” &&
  “ (((@Zlength Int) (work_h)) = k) ” &&
  “ (((@Zlength Int) (work_i)) = k) ” &&
  “ (((@Zlength Int) (buffer_h)) = k) ” &&
  “ (((@Zlength Int) (buffer_i)) = k) ” &&
  “ (WorkspacePrefixNLogN l work_h work_i k) ” &&
  “ (WorkspacePrefixNLogN l buffer_h buffer_i k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((( &( "bufferHeight" ) ) + (k * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) (k + 1) heightSize)
  ** (intArray.full ( &( "workIndex" ) ) (k + 1) (work_i ++ (k :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "workIndex" ) ) (k + 1) heightSize)
  ** (intArray.full ( &( "workHeight" ) ) (k + 1) (work_h ++ ((Znth k l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "workHeight" ) ) (k + 1) heightSize)
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) k buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) k buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)

noncomputable def maxAreaNLogN_partial_solve_wit_5 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (work_h : (List Int)) (work_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= heightSize)) (PreH7 : (((@Zlength Int) (work_h)) = k)) (PreH8 : (((@Zlength Int) (work_i)) = k)) (PreH9 : (((@Zlength Int) (buffer_h)) = k)) (PreH10 : (((@Zlength Int) (buffer_i)) = k)) (PreH11 : (WorkspacePrefixNLogN l work_h work_i k)) (PreH12 : (WorkspacePrefixNLogN l buffer_h buffer_i k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full ( &( "bufferHeight" ) ) (k + 1) (buffer_h ++ ((Znth k l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) (k + 1) heightSize)
  ** (intArray.full ( &( "workIndex" ) ) (k + 1) (work_i ++ (k :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "workIndex" ) ) (k + 1) heightSize)
  ** (intArray.full ( &( "workHeight" ) ) (k + 1) (work_h ++ ((Znth k l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "workHeight" ) ) (k + 1) heightSize)
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) k buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) k heightSize)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ (k < heightSize) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= heightSize) ” &&
  “ (((@Zlength Int) (work_h)) = k) ” &&
  “ (((@Zlength Int) (work_i)) = k) ” &&
  “ (((@Zlength Int) (buffer_h)) = k) ” &&
  “ (((@Zlength Int) (buffer_i)) = k) ” &&
  “ (WorkspacePrefixNLogN l work_h work_i k) ” &&
  “ (WorkspacePrefixNLogN l buffer_h buffer_i k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((( &( "bufferIndex" ) ) + (k * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) (k + 1) heightSize)
  ** (intArray.full ( &( "bufferHeight" ) ) (k + 1) (buffer_h ++ ((Znth k l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) (k + 1) heightSize)
  ** (intArray.full ( &( "workIndex" ) ) (k + 1) (work_i ++ (k :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "workIndex" ) ) (k + 1) heightSize)
  ** (intArray.full ( &( "workHeight" ) ) (k + 1) (work_h ++ ((Znth k l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "workHeight" ) ) (k + 1) heightSize)
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) k buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)

noncomputable def maxAreaNLogN_partial_solve_wit_6 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (work0_h : (List Int)) (work0_i : (List Int)) (buffer0_h : (List Int)) (buffer0_i : (List Int)) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (((@Zlength Int) (work0_h)) = heightSize)) (PreH5 : (((@Zlength Int) (work0_i)) = heightSize)) (PreH6 : (((@Zlength Int) (buffer0_h)) = heightSize)) (PreH7 : (((@Zlength Int) (buffer0_i)) = heightSize)) (PreH8 : (WorkspacePrefixNLogN l work0_h work0_i heightSize)) (PreH9 : (WorkspacePrefixNLogN l buffer0_h buffer0_i heightSize)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full (( &( "workHeight" ) ) + ((0 : Int) * sizeof(INT))) heightSize work0_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full (( &( "workIndex" ) ) + ((0 : Int) * sizeof(INT))) heightSize work0_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full (( &( "bufferHeight" ) ) + ((0 : Int) * sizeof(INT))) heightSize buffer0_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full (( &( "bufferIndex" ) ) + ((0 : Int) * sizeof(INT))) heightSize buffer0_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ (((@Zlength Int) (work0_h)) = heightSize) ” &&
  “ (((@Zlength Int) (work0_i)) = heightSize) ” &&
  “ (((@Zlength Int) (buffer0_h)) = heightSize) ” &&
  “ (((@Zlength Int) (buffer0_i)) = heightSize) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= heightSize) ” &&
  “ (heightSize <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (((@Zlength Int) (work0_h)) = heightSize) ” &&
  “ (((@Zlength Int) (work0_i)) = heightSize) ” &&
  “ (((@Zlength Int) (buffer0_h)) = heightSize) ” &&
  “ (((@Zlength Int) (buffer0_i)) = heightSize) ” &&
  “ (WorkspacePrefixNLogN l work0_h work0_i heightSize) ” &&
  “ (WorkspacePrefixNLogN l buffer0_h buffer0_i heightSize) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full (( &( "workHeight" ) ) + ((0 : Int) * sizeof(INT))) heightSize work0_h)
  ** (intArray.full (( &( "workIndex" ) ) + ((0 : Int) * sizeof(INT))) heightSize work0_i)
  ** (intArray.full (( &( "bufferHeight" ) ) + ((0 : Int) * sizeof(INT))) heightSize buffer0_h)
  ** (intArray.full (( &( "bufferIndex" ) ) + ((0 : Int) * sizeof(INT))) heightSize buffer0_i)
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)

noncomputable def maxAreaNLogN_partial_solve_wit_7 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((( &( "workIndex" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) sorted_i (0 : Int))))
  ** (intArray.missing_i ( &( "workIndex" ) ) (0 : Int) (0 : Int) heightSize sorted_i)
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)

noncomputable def maxAreaNLogN_partial_solve_wit_8 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) ,
forall (PreH1 : (2 <= heightSize)) (PreH2 : (heightSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = heightSize)) (PreH4 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((( &( "workIndex" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) sorted_i (0 : Int))))
  ** (intArray.missing_i ( &( "workIndex" ) ) (0 : Int) (0 : Int) heightSize sorted_i)
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)

noncomputable def maxAreaNLogN_partial_solve_wit_9 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : ((0 : Int) <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : ((0 : Int) <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ (k < heightSize) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k <= heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((( &( "workIndex" ) ) + (k * sizeof(INT)))) # Int |-> ((Znth k sorted_i (0 : Int))))
  ** (intArray.missing_i ( &( "workIndex" ) ) k (0 : Int) heightSize sorted_i)
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)

noncomputable def maxAreaNLogN_partial_solve_wit_10 : Prop :=
  forall (l : (List Int)) (height : Int) (heightSize : Int) (sorted_h : (List Int)) (sorted_i : (List Int)) (buffer_h : (List Int)) (buffer_i : (List Int)) (k : Int) (minimumIndex : Int) (maximumIndex : Int) (maximumArea : Int) ,
forall (PreH1 : (k < heightSize)) (PreH2 : (2 <= heightSize)) (PreH3 : (heightSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = heightSize)) (PreH5 : (1 <= k)) (PreH6 : (k <= heightSize)) (PreH7 : ((0 : Int) <= minimumIndex)) (PreH8 : (minimumIndex <= maximumIndex)) (PreH9 : (maximumIndex < heightSize)) (PreH10 : ((0 : Int) <= maximumArea)) (PreH11 : (maximumArea <= 999990000)) (PreH12 : (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i)) (PreH13 : (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex)) (PreH14 : (ProcessedContainerMaximumNLogN l sorted_i k maximumArea)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.full height heightSize l)
  ** (intArray.full ( &( "workHeight" ) ) heightSize sorted_h)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)
|--
  “ (k < heightSize) ” &&
  “ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ (1 <= k) ” &&
  “ (k <= heightSize) ” &&
  “ ((0 : Int) <= minimumIndex) ” &&
  “ (minimumIndex <= maximumIndex) ” &&
  “ (maximumIndex < heightSize) ” &&
  “ ((0 : Int) <= maximumArea) ” &&
  “ (maximumArea <= 999990000) ” &&
  “ (SortedHeightIndexWorkspaceNLogN l sorted_h sorted_i) ” &&
  “ (ProcessedIndexEndpointsNLogN sorted_i k minimumIndex maximumIndex) ” &&
  “ (ProcessedContainerMaximumNLogN l sorted_i k maximumArea) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((( &( "workHeight" ) ) + (k * sizeof(INT)))) # Int |-> ((Znth k sorted_h (0 : Int))))
  ** (intArray.missing_i ( &( "workHeight" ) ) k (0 : Int) heightSize sorted_h)
  ** (intArray.full ( &( "workIndex" ) ) heightSize sorted_i)
  ** (intArray.full height heightSize l)
  ** (intArray.undef_seg ( &( "workHeight" ) ) heightSize 100000)
  ** (intArray.undef_seg ( &( "workIndex" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferHeight" ) ) heightSize buffer_h)
  ** (intArray.undef_seg ( &( "bufferHeight" ) ) heightSize 100000)
  ** (intArray.full ( &( "bufferIndex" ) ) heightSize buffer_i)
  ** (intArray.undef_seg ( &( "bufferIndex" ) ) heightSize 100000)


structure VC_Correct : Type where
  proof_of_mergeHeightIndexRunsNLogN_safety_wit_1 : mergeHeightIndexRunsNLogN_safety_wit_1
  proof_of_mergeHeightIndexRunsNLogN_safety_wit_2 : mergeHeightIndexRunsNLogN_safety_wit_2
  proof_of_mergeHeightIndexRunsNLogN_safety_wit_3 : mergeHeightIndexRunsNLogN_safety_wit_3
  proof_of_mergeHeightIndexRunsNLogN_safety_wit_4 : mergeHeightIndexRunsNLogN_safety_wit_4
  proof_of_mergeHeightIndexRunsNLogN_safety_wit_5 : mergeHeightIndexRunsNLogN_safety_wit_5
  proof_of_mergeHeightIndexRunsNLogN_safety_wit_6 : mergeHeightIndexRunsNLogN_safety_wit_6
  proof_of_mergeHeightIndexRunsNLogN_safety_wit_7 : mergeHeightIndexRunsNLogN_safety_wit_7
  proof_of_mergeHeightIndexRunsNLogN_safety_wit_8 : mergeHeightIndexRunsNLogN_safety_wit_8
  proof_of_mergeHeightIndexRunsNLogN_safety_wit_9 : mergeHeightIndexRunsNLogN_safety_wit_9
  proof_of_mergeHeightIndexRunsNLogN_entail_wit_3_1 : mergeHeightIndexRunsNLogN_entail_wit_3_1
  proof_of_mergeHeightIndexRunsNLogN_entail_wit_3_2 : mergeHeightIndexRunsNLogN_entail_wit_3_2
  proof_of_mergeHeightIndexRunsNLogN_entail_wit_5_1 : mergeHeightIndexRunsNLogN_entail_wit_5_1
  proof_of_mergeHeightIndexRunsNLogN_entail_wit_5_2 : mergeHeightIndexRunsNLogN_entail_wit_5_2
  proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_1 : mergeHeightIndexRunsNLogN_partial_solve_wit_1
  proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_2 : mergeHeightIndexRunsNLogN_partial_solve_wit_2
  proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_3 : mergeHeightIndexRunsNLogN_partial_solve_wit_3
  proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_4 : mergeHeightIndexRunsNLogN_partial_solve_wit_4
  proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_5 : mergeHeightIndexRunsNLogN_partial_solve_wit_5
  proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_6 : mergeHeightIndexRunsNLogN_partial_solve_wit_6
  proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_7 : mergeHeightIndexRunsNLogN_partial_solve_wit_7
  proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_8 : mergeHeightIndexRunsNLogN_partial_solve_wit_8
  proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_9 : mergeHeightIndexRunsNLogN_partial_solve_wit_9
  proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_10 : mergeHeightIndexRunsNLogN_partial_solve_wit_10
  proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_11 : mergeHeightIndexRunsNLogN_partial_solve_wit_11
  proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_12 : mergeHeightIndexRunsNLogN_partial_solve_wit_12
  proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_13 : mergeHeightIndexRunsNLogN_partial_solve_wit_13
  proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_14 : mergeHeightIndexRunsNLogN_partial_solve_wit_14
  proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_15 : mergeHeightIndexRunsNLogN_partial_solve_wit_15
  proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_16 : mergeHeightIndexRunsNLogN_partial_solve_wit_16
  proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_17 : mergeHeightIndexRunsNLogN_partial_solve_wit_17
  proof_of_mergeHeightIndexRunsNLogN_partial_solve_wit_18 : mergeHeightIndexRunsNLogN_partial_solve_wit_18
  proof_of_sortHeightIndexRangeNLogN_safety_wit_1 : sortHeightIndexRangeNLogN_safety_wit_1
  proof_of_sortHeightIndexRangeNLogN_safety_wit_2 : sortHeightIndexRangeNLogN_safety_wit_2
  proof_of_sortHeightIndexRangeNLogN_safety_wit_4 : sortHeightIndexRangeNLogN_safety_wit_4
  proof_of_sortHeightIndexRangeNLogN_safety_wit_5 : sortHeightIndexRangeNLogN_safety_wit_5
  proof_of_sortHeightIndexRangeNLogN_safety_wit_6 : sortHeightIndexRangeNLogN_safety_wit_6
  proof_of_sortHeightIndexRangeNLogN_safety_wit_7 : sortHeightIndexRangeNLogN_safety_wit_7
  proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_1 : sortHeightIndexRangeNLogN_partial_solve_wit_1
  proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_2 : sortHeightIndexRangeNLogN_partial_solve_wit_2
  proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_3 : sortHeightIndexRangeNLogN_partial_solve_wit_3
  proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_4 : sortHeightIndexRangeNLogN_partial_solve_wit_4
  proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_5 : sortHeightIndexRangeNLogN_partial_solve_wit_5
  proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_6 : sortHeightIndexRangeNLogN_partial_solve_wit_6
  proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_7 : sortHeightIndexRangeNLogN_partial_solve_wit_7
  proof_of_maxAreaNLogN_safety_wit_1 : maxAreaNLogN_safety_wit_1
  proof_of_maxAreaNLogN_safety_wit_2 : maxAreaNLogN_safety_wit_2
  proof_of_maxAreaNLogN_safety_wit_3 : maxAreaNLogN_safety_wit_3
  proof_of_maxAreaNLogN_safety_wit_4 : maxAreaNLogN_safety_wit_4
  proof_of_maxAreaNLogN_safety_wit_5 : maxAreaNLogN_safety_wit_5
  proof_of_maxAreaNLogN_safety_wit_6 : maxAreaNLogN_safety_wit_6
  proof_of_maxAreaNLogN_safety_wit_7 : maxAreaNLogN_safety_wit_7
  proof_of_maxAreaNLogN_safety_wit_8 : maxAreaNLogN_safety_wit_8
  proof_of_maxAreaNLogN_safety_wit_9 : maxAreaNLogN_safety_wit_9
  proof_of_maxAreaNLogN_safety_wit_10 : maxAreaNLogN_safety_wit_10
  proof_of_maxAreaNLogN_safety_wit_11 : maxAreaNLogN_safety_wit_11
  proof_of_maxAreaNLogN_safety_wit_14 : maxAreaNLogN_safety_wit_14
  proof_of_maxAreaNLogN_safety_wit_15 : maxAreaNLogN_safety_wit_15
  proof_of_maxAreaNLogN_safety_wit_16 : maxAreaNLogN_safety_wit_16
  proof_of_maxAreaNLogN_safety_wit_17 : maxAreaNLogN_safety_wit_17
  proof_of_maxAreaNLogN_safety_wit_18 : maxAreaNLogN_safety_wit_18
  proof_of_maxAreaNLogN_safety_wit_19 : maxAreaNLogN_safety_wit_19
  proof_of_maxAreaNLogN_safety_wit_20 : maxAreaNLogN_safety_wit_20
  proof_of_maxAreaNLogN_safety_wit_21 : maxAreaNLogN_safety_wit_21
  proof_of_maxAreaNLogN_safety_wit_22 : maxAreaNLogN_safety_wit_22
  proof_of_maxAreaNLogN_safety_wit_23 : maxAreaNLogN_safety_wit_23
  proof_of_maxAreaNLogN_safety_wit_24 : maxAreaNLogN_safety_wit_24
  proof_of_maxAreaNLogN_safety_wit_25 : maxAreaNLogN_safety_wit_25
  proof_of_maxAreaNLogN_safety_wit_26 : maxAreaNLogN_safety_wit_26
  proof_of_maxAreaNLogN_safety_wit_27 : maxAreaNLogN_safety_wit_27
  proof_of_maxAreaNLogN_safety_wit_28 : maxAreaNLogN_safety_wit_28
  proof_of_maxAreaNLogN_safety_wit_29 : maxAreaNLogN_safety_wit_29
  proof_of_maxAreaNLogN_safety_wit_30 : maxAreaNLogN_safety_wit_30
  proof_of_maxAreaNLogN_safety_wit_31 : maxAreaNLogN_safety_wit_31
  proof_of_maxAreaNLogN_safety_wit_32 : maxAreaNLogN_safety_wit_32
  proof_of_maxAreaNLogN_safety_wit_33 : maxAreaNLogN_safety_wit_33
  proof_of_maxAreaNLogN_safety_wit_34 : maxAreaNLogN_safety_wit_34
  proof_of_maxAreaNLogN_safety_wit_35 : maxAreaNLogN_safety_wit_35
  proof_of_maxAreaNLogN_safety_wit_36 : maxAreaNLogN_safety_wit_36
  proof_of_maxAreaNLogN_safety_wit_37 : maxAreaNLogN_safety_wit_37
  proof_of_maxAreaNLogN_safety_wit_38 : maxAreaNLogN_safety_wit_38
  proof_of_maxAreaNLogN_safety_wit_39 : maxAreaNLogN_safety_wit_39
  proof_of_maxAreaNLogN_safety_wit_40 : maxAreaNLogN_safety_wit_40
  proof_of_maxAreaNLogN_safety_wit_41 : maxAreaNLogN_safety_wit_41
  proof_of_maxAreaNLogN_safety_wit_42 : maxAreaNLogN_safety_wit_42
  proof_of_maxAreaNLogN_safety_wit_43 : maxAreaNLogN_safety_wit_43
  proof_of_maxAreaNLogN_safety_wit_44 : maxAreaNLogN_safety_wit_44
  proof_of_maxAreaNLogN_safety_wit_45 : maxAreaNLogN_safety_wit_45
  proof_of_maxAreaNLogN_safety_wit_46 : maxAreaNLogN_safety_wit_46
  proof_of_maxAreaNLogN_safety_wit_47 : maxAreaNLogN_safety_wit_47
  proof_of_maxAreaNLogN_safety_wit_48 : maxAreaNLogN_safety_wit_48
  proof_of_maxAreaNLogN_safety_wit_49 : maxAreaNLogN_safety_wit_49
  proof_of_maxAreaNLogN_safety_wit_50 : maxAreaNLogN_safety_wit_50
  proof_of_maxAreaNLogN_safety_wit_51 : maxAreaNLogN_safety_wit_51
  proof_of_maxAreaNLogN_safety_wit_52 : maxAreaNLogN_safety_wit_52
  proof_of_maxAreaNLogN_safety_wit_53 : maxAreaNLogN_safety_wit_53
  proof_of_maxAreaNLogN_safety_wit_54 : maxAreaNLogN_safety_wit_54
  proof_of_maxAreaNLogN_safety_wit_55 : maxAreaNLogN_safety_wit_55
  proof_of_maxAreaNLogN_safety_wit_56 : maxAreaNLogN_safety_wit_56
  proof_of_maxAreaNLogN_safety_wit_57 : maxAreaNLogN_safety_wit_57
  proof_of_maxAreaNLogN_safety_wit_58 : maxAreaNLogN_safety_wit_58
  proof_of_maxAreaNLogN_safety_wit_59 : maxAreaNLogN_safety_wit_59
  proof_of_maxAreaNLogN_safety_wit_60 : maxAreaNLogN_safety_wit_60
  proof_of_maxAreaNLogN_safety_wit_61 : maxAreaNLogN_safety_wit_61
  proof_of_maxAreaNLogN_safety_wit_62 : maxAreaNLogN_safety_wit_62
  proof_of_maxAreaNLogN_safety_wit_63 : maxAreaNLogN_safety_wit_63
  proof_of_maxAreaNLogN_safety_wit_64 : maxAreaNLogN_safety_wit_64
  proof_of_maxAreaNLogN_safety_wit_65 : maxAreaNLogN_safety_wit_65
  proof_of_maxAreaNLogN_safety_wit_66 : maxAreaNLogN_safety_wit_66
  proof_of_maxAreaNLogN_safety_wit_67 : maxAreaNLogN_safety_wit_67
  proof_of_maxAreaNLogN_safety_wit_68 : maxAreaNLogN_safety_wit_68
  proof_of_maxAreaNLogN_safety_wit_69 : maxAreaNLogN_safety_wit_69
  proof_of_maxAreaNLogN_safety_wit_70 : maxAreaNLogN_safety_wit_70
  proof_of_maxAreaNLogN_safety_wit_71 : maxAreaNLogN_safety_wit_71
  proof_of_maxAreaNLogN_safety_wit_72 : maxAreaNLogN_safety_wit_72
  proof_of_maxAreaNLogN_safety_wit_73 : maxAreaNLogN_safety_wit_73
  proof_of_maxAreaNLogN_safety_wit_74 : maxAreaNLogN_safety_wit_74
  proof_of_maxAreaNLogN_safety_wit_75 : maxAreaNLogN_safety_wit_75
  proof_of_maxAreaNLogN_safety_wit_76 : maxAreaNLogN_safety_wit_76
  proof_of_maxAreaNLogN_safety_wit_77 : maxAreaNLogN_safety_wit_77
  proof_of_maxAreaNLogN_safety_wit_78 : maxAreaNLogN_safety_wit_78
  proof_of_maxAreaNLogN_safety_wit_79 : maxAreaNLogN_safety_wit_79
  proof_of_maxAreaNLogN_safety_wit_80 : maxAreaNLogN_safety_wit_80
  proof_of_maxAreaNLogN_return_wit_1 : maxAreaNLogN_return_wit_1
  proof_of_maxAreaNLogN_partial_solve_wit_1 : maxAreaNLogN_partial_solve_wit_1
  proof_of_maxAreaNLogN_partial_solve_wit_2 : maxAreaNLogN_partial_solve_wit_2
  proof_of_maxAreaNLogN_partial_solve_wit_3 : maxAreaNLogN_partial_solve_wit_3
  proof_of_maxAreaNLogN_partial_solve_wit_4 : maxAreaNLogN_partial_solve_wit_4
  proof_of_maxAreaNLogN_partial_solve_wit_5 : maxAreaNLogN_partial_solve_wit_5
  proof_of_maxAreaNLogN_partial_solve_wit_6 : maxAreaNLogN_partial_solve_wit_6
  proof_of_maxAreaNLogN_partial_solve_wit_7 : maxAreaNLogN_partial_solve_wit_7
  proof_of_maxAreaNLogN_partial_solve_wit_8 : maxAreaNLogN_partial_solve_wit_8
  proof_of_maxAreaNLogN_partial_solve_wit_9 : maxAreaNLogN_partial_solve_wit_9
  proof_of_maxAreaNLogN_partial_solve_wit_10 : maxAreaNLogN_partial_solve_wit_10
  proof_of_mergeHeightIndexRunsNLogN_entail_wit_1 : mergeHeightIndexRunsNLogN_entail_wit_1
  proof_of_mergeHeightIndexRunsNLogN_entail_wit_2_1 : mergeHeightIndexRunsNLogN_entail_wit_2_1
  proof_of_mergeHeightIndexRunsNLogN_entail_wit_2_2 : mergeHeightIndexRunsNLogN_entail_wit_2_2
  proof_of_mergeHeightIndexRunsNLogN_entail_wit_4 : mergeHeightIndexRunsNLogN_entail_wit_4
  proof_of_mergeHeightIndexRunsNLogN_entail_wit_6 : mergeHeightIndexRunsNLogN_entail_wit_6
  proof_of_mergeHeightIndexRunsNLogN_return_wit_1 : mergeHeightIndexRunsNLogN_return_wit_1
  proof_of_sortHeightIndexRangeNLogN_safety_wit_3 : sortHeightIndexRangeNLogN_safety_wit_3
  proof_of_sortHeightIndexRangeNLogN_entail_wit_1 : sortHeightIndexRangeNLogN_entail_wit_1
  proof_of_sortHeightIndexRangeNLogN_entail_wit_2 : sortHeightIndexRangeNLogN_entail_wit_2
  proof_of_sortHeightIndexRangeNLogN_return_wit_1 : sortHeightIndexRangeNLogN_return_wit_1
  proof_of_sortHeightIndexRangeNLogN_return_wit_2 : sortHeightIndexRangeNLogN_return_wit_2
  proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_1_pure : sortHeightIndexRangeNLogN_partial_solve_wit_1_pure
  proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_2_pure : sortHeightIndexRangeNLogN_partial_solve_wit_2_pure
  proof_of_sortHeightIndexRangeNLogN_partial_solve_wit_3_pure : sortHeightIndexRangeNLogN_partial_solve_wit_3_pure
  proof_of_maxAreaNLogN_safety_wit_12 : maxAreaNLogN_safety_wit_12
  proof_of_maxAreaNLogN_safety_wit_13 : maxAreaNLogN_safety_wit_13
  proof_of_maxAreaNLogN_entail_wit_1 : maxAreaNLogN_entail_wit_1
  proof_of_maxAreaNLogN_entail_wit_2 : maxAreaNLogN_entail_wit_2
  proof_of_maxAreaNLogN_entail_wit_3 : maxAreaNLogN_entail_wit_3
  proof_of_maxAreaNLogN_entail_wit_4 : maxAreaNLogN_entail_wit_4
  proof_of_maxAreaNLogN_entail_wit_5 : maxAreaNLogN_entail_wit_5
  proof_of_maxAreaNLogN_entail_wit_6_1 : maxAreaNLogN_entail_wit_6_1
  proof_of_maxAreaNLogN_entail_wit_6_2 : maxAreaNLogN_entail_wit_6_2
  proof_of_maxAreaNLogN_entail_wit_6_3 : maxAreaNLogN_entail_wit_6_3
  proof_of_maxAreaNLogN_entail_wit_6_4 : maxAreaNLogN_entail_wit_6_4
  proof_of_maxAreaNLogN_entail_wit_6_5 : maxAreaNLogN_entail_wit_6_5
  proof_of_maxAreaNLogN_entail_wit_7_1 : maxAreaNLogN_entail_wit_7_1
  proof_of_maxAreaNLogN_entail_wit_7_2 : maxAreaNLogN_entail_wit_7_2
  proof_of_maxAreaNLogN_entail_wit_7_3 : maxAreaNLogN_entail_wit_7_3
  proof_of_maxAreaNLogN_entail_wit_7_4 : maxAreaNLogN_entail_wit_7_4
  proof_of_maxAreaNLogN_entail_wit_8_1 : maxAreaNLogN_entail_wit_8_1
  proof_of_maxAreaNLogN_entail_wit_8_2 : maxAreaNLogN_entail_wit_8_2
  proof_of_maxAreaNLogN_entail_wit_8_3 : maxAreaNLogN_entail_wit_8_3
  proof_of_maxAreaNLogN_entail_wit_8_4 : maxAreaNLogN_entail_wit_8_4
  proof_of_maxAreaNLogN_entail_wit_9_1 : maxAreaNLogN_entail_wit_9_1
  proof_of_maxAreaNLogN_entail_wit_9_2 : maxAreaNLogN_entail_wit_9_2
  proof_of_maxAreaNLogN_entail_wit_9_3 : maxAreaNLogN_entail_wit_9_3
  proof_of_maxAreaNLogN_entail_wit_9_4 : maxAreaNLogN_entail_wit_9_4
  proof_of_maxAreaNLogN_entail_wit_9_5 : maxAreaNLogN_entail_wit_9_5
  proof_of_maxAreaNLogN_entail_wit_9_6 : maxAreaNLogN_entail_wit_9_6
  proof_of_maxAreaNLogN_entail_wit_9_7 : maxAreaNLogN_entail_wit_9_7
  proof_of_maxAreaNLogN_entail_wit_9_8 : maxAreaNLogN_entail_wit_9_8
  proof_of_maxAreaNLogN_entail_wit_9_9 : maxAreaNLogN_entail_wit_9_9
  proof_of_maxAreaNLogN_entail_wit_9_10 : maxAreaNLogN_entail_wit_9_10
  proof_of_maxAreaNLogN_entail_wit_9_11 : maxAreaNLogN_entail_wit_9_11
  proof_of_maxAreaNLogN_entail_wit_9_12 : maxAreaNLogN_entail_wit_9_12
  proof_of_maxAreaNLogN_entail_wit_9_13 : maxAreaNLogN_entail_wit_9_13
  proof_of_maxAreaNLogN_entail_wit_9_14 : maxAreaNLogN_entail_wit_9_14
  proof_of_maxAreaNLogN_entail_wit_9_15 : maxAreaNLogN_entail_wit_9_15
  proof_of_maxAreaNLogN_entail_wit_9_16 : maxAreaNLogN_entail_wit_9_16
  proof_of_maxAreaNLogN_entail_wit_9_17 : maxAreaNLogN_entail_wit_9_17
  proof_of_maxAreaNLogN_entail_wit_9_18 : maxAreaNLogN_entail_wit_9_18
  proof_of_maxAreaNLogN_entail_wit_9_19 : maxAreaNLogN_entail_wit_9_19
  proof_of_maxAreaNLogN_entail_wit_9_20 : maxAreaNLogN_entail_wit_9_20
  proof_of_maxAreaNLogN_entail_wit_9_21 : maxAreaNLogN_entail_wit_9_21
  proof_of_maxAreaNLogN_entail_wit_9_22 : maxAreaNLogN_entail_wit_9_22
  proof_of_maxAreaNLogN_entail_wit_9_23 : maxAreaNLogN_entail_wit_9_23
  proof_of_maxAreaNLogN_entail_wit_9_24 : maxAreaNLogN_entail_wit_9_24
  proof_of_maxAreaNLogN_entail_wit_10 : maxAreaNLogN_entail_wit_10

end SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_goal
