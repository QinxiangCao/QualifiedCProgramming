import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.NOIP.y2001.P1025.p1025_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.NOIP.y2001.P1025.p1025_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.NOIP.y2001.P1025.p1025_lib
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

noncomputable def count_partitions_safety_wit_1 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 200)) (PreH3 : ((0 : Int) <= k)) (PreH4 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def count_partitions_safety_wit_2 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (n < (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ False ”

noncomputable def count_partitions_safety_wit_3 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (n >= (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def count_partitions_safety_wit_4 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (k < (0 : Int))) (PreH2 : (n >= (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 200)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ False ”

noncomputable def count_partitions_safety_wit_5 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (k >= (0 : Int))) (PreH2 : (n >= (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 200)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def count_partitions_safety_wit_6 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : (k >= (0 : Int))) (PreH3 : (n >= (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def count_partitions_safety_wit_7 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (k = (0 : Int))) (PreH2 : (n = (0 : Int))) (PreH3 : (k >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 200)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def count_partitions_safety_wit_8 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (n ≠ (0 : Int))) (PreH2 : (k >= (0 : Int))) (PreH3 : (n >= (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def count_partitions_safety_wit_9 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (k ≠ (0 : Int))) (PreH2 : (n = (0 : Int))) (PreH3 : (k >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 200)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def count_partitions_safety_wit_10 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : (n ≠ (0 : Int))) (PreH3 : (k >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 200)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ False ”

noncomputable def count_partitions_safety_wit_11 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (n ≠ (0 : Int))) (PreH2 : (k ≠ (0 : Int))) (PreH3 : (n = (0 : Int))) (PreH4 : (k >= (0 : Int))) (PreH5 : (n >= (0 : Int))) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 200)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ False ”

noncomputable def count_partitions_safety_wit_12 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (n ≠ (0 : Int))) (PreH2 : (n ≠ (0 : Int))) (PreH3 : (k >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 200)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def count_partitions_safety_wit_13 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : (k ≠ (0 : Int))) (PreH3 : (n = (0 : Int))) (PreH4 : (k >= (0 : Int))) (PreH5 : (n >= (0 : Int))) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 200)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def count_partitions_safety_wit_14 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (k = (0 : Int))) (PreH2 : (n ≠ (0 : Int))) (PreH3 : (n ≠ (0 : Int))) (PreH4 : (k >= (0 : Int))) (PreH5 : (n >= (0 : Int))) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 200)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def count_partitions_safety_wit_15 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (k ≠ (0 : Int))) (PreH2 : (n ≠ (0 : Int))) (PreH3 : (n ≠ (0 : Int))) (PreH4 : (k >= (0 : Int))) (PreH5 : (n >= (0 : Int))) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 200)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def count_partitions_safety_wit_16 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (k = 1)) (PreH2 : (k ≠ (0 : Int))) (PreH3 : (n ≠ (0 : Int))) (PreH4 : (n ≠ (0 : Int))) (PreH5 : (k >= (0 : Int))) (PreH6 : (n >= (0 : Int))) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 200)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def count_partitions_safety_wit_17 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (n < k)) (PreH2 : (k ≠ 1)) (PreH3 : (k ≠ (0 : Int))) (PreH4 : (n ≠ (0 : Int))) (PreH5 : (n ≠ (0 : Int))) (PreH6 : (k >= (0 : Int))) (PreH7 : (n >= (0 : Int))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 200)) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def count_partitions_safety_wit_18 : Prop :=
  (
forall (n : Int) (k : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (PartitionCount (n - k) k retval_2)) (PreH2 : (PartitionCount (n - 1) (k - 1) retval)) (PreH3 : (n >= k)) (PreH4 : (k ≠ 1)) (PreH5 : (k ≠ (0 : Int))) (PreH6 : (n ≠ (0 : Int))) (PreH7 : (n ≠ (0 : Int))) (PreH8 : (k >= (0 : Int))) (PreH9 : (n >= (0 : Int))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 200)) (PreH12 : ((0 : Int) <= k)) (PreH13 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((retval + retval_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval + retval_2)) ”
) ∨
(
forall (n : Int) (k : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (PartitionCount (n - k) k retval_2)) (PreH2 : (PartitionCount (n - 1) (k - 1) retval)) (PreH3 : (n >= k)) (PreH4 : (k ≠ 1)) (PreH5 : (k ≠ (0 : Int))) (PreH6 : (n ≠ (0 : Int))) (PreH7 : (n ≠ (0 : Int))) (PreH8 : (k >= (0 : Int))) (PreH9 : (n >= (0 : Int))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 200)) (PreH12 : ((0 : Int) <= k)) (PreH13 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((retval + retval_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval + retval_2)) ”
)

noncomputable def count_partitions_safety_wit_18_split_goal_1 : Prop :=
  forall (n : Int) (k : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (PartitionCount (n - k) k retval_2)) (PreH2 : (PartitionCount (n - 1) (k - 1) retval)) (PreH3 : (n >= k)) (PreH4 : (k ≠ 1)) (PreH5 : (k ≠ (0 : Int))) (PreH6 : (n ≠ (0 : Int))) (PreH7 : (n ≠ (0 : Int))) (PreH8 : (k >= (0 : Int))) (PreH9 : (n >= (0 : Int))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 200)) (PreH12 : ((0 : Int) <= k)) (PreH13 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((retval + retval_2) <= INT_MAX) ”

noncomputable def count_partitions_safety_wit_18_split_goal_2 : Prop :=
  forall (n : Int) (k : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (PartitionCount (n - k) k retval_2)) (PreH2 : (PartitionCount (n - 1) (k - 1) retval)) (PreH3 : (n >= k)) (PreH4 : (k ≠ 1)) (PreH5 : (k ≠ (0 : Int))) (PreH6 : (n ≠ (0 : Int))) (PreH7 : (n ≠ (0 : Int))) (PreH8 : (k >= (0 : Int))) (PreH9 : (n >= (0 : Int))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 200)) (PreH12 : ((0 : Int) <= k)) (PreH13 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((INT_MIN) <= (retval + retval_2)) ”

noncomputable def count_partitions_safety_wit_19 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (n >= k)) (PreH2 : (k ≠ 1)) (PreH3 : (k ≠ (0 : Int))) (PreH4 : (n ≠ (0 : Int))) (PreH5 : (n ≠ (0 : Int))) (PreH6 : (k >= (0 : Int))) (PreH7 : (n >= (0 : Int))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 200)) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((k - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k - 1)) ”

noncomputable def count_partitions_safety_wit_20 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (n >= k)) (PreH2 : (k ≠ 1)) (PreH3 : (k ≠ (0 : Int))) (PreH4 : (n ≠ (0 : Int))) (PreH5 : (n ≠ (0 : Int))) (PreH6 : (k >= (0 : Int))) (PreH7 : (n >= (0 : Int))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 200)) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def count_partitions_safety_wit_21 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (n >= k)) (PreH2 : (k ≠ 1)) (PreH3 : (k ≠ (0 : Int))) (PreH4 : (n ≠ (0 : Int))) (PreH5 : (n ≠ (0 : Int))) (PreH6 : (k >= (0 : Int))) (PreH7 : (n >= (0 : Int))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 200)) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def count_partitions_safety_wit_22 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (n >= k)) (PreH2 : (k ≠ 1)) (PreH3 : (k ≠ (0 : Int))) (PreH4 : (n ≠ (0 : Int))) (PreH5 : (n ≠ (0 : Int))) (PreH6 : (k >= (0 : Int))) (PreH7 : (n >= (0 : Int))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 200)) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def count_partitions_safety_wit_23 : Prop :=
  forall (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : (PartitionCount (n - 1) (k - 1) retval)) (PreH2 : (n >= k)) (PreH3 : (k ≠ 1)) (PreH4 : (k ≠ (0 : Int))) (PreH5 : (n ≠ (0 : Int))) (PreH6 : (n ≠ (0 : Int))) (PreH7 : (k >= (0 : Int))) (PreH8 : (n >= (0 : Int))) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 200)) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k <= 6)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
|--
  “ ((n - k) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - k)) ”

noncomputable def count_partitions_return_wit_1 : Prop :=
  (
forall (n : Int) (k : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (PartitionCount (n - k) k retval_2)) (PreH2 : (PartitionCount (n - 1) (k - 1) retval)) (PreH3 : (n >= k)) (PreH4 : (k ≠ 1)) (PreH5 : (k ≠ (0 : Int))) (PreH6 : (n ≠ (0 : Int))) (PreH7 : (n ≠ (0 : Int))) (PreH8 : (k >= (0 : Int))) (PreH9 : (n >= (0 : Int))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 200)) (PreH12 : ((0 : Int) <= k)) (PreH13 : (k <= 6)) ,
  TT && emp 
|--
  “ (PartitionCount n k (retval + retval_2)) ”
  &&  emp
) ∨
(
forall (n : Int) (k : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (PartitionCount (n - k) k retval_2)) (PreH2 : (PartitionCount (n - 1) (k - 1) retval)) (PreH3 : (n >= k)) (PreH4 : (k ≠ 1)) (PreH5 : (k ≠ (0 : Int))) (PreH6 : (n ≠ (0 : Int))) (PreH7 : (n ≠ (0 : Int))) (PreH8 : (k >= (0 : Int))) (PreH9 : (n >= (0 : Int))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 200)) (PreH12 : ((0 : Int) <= k)) (PreH13 : (k <= 6)) ,
  TT && emp 
|--
  “ (PartitionCount n k (retval + retval_2)) ”
  &&  emp
)

noncomputable def count_partitions_return_wit_1_split_goal_1 : Prop :=
  forall (n : Int) (k : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (PartitionCount (n - k) k retval_2)) (PreH2 : (PartitionCount (n - 1) (k - 1) retval)) (PreH3 : (n >= k)) (PreH4 : (k ≠ 1)) (PreH5 : (k ≠ (0 : Int))) (PreH6 : (n ≠ (0 : Int))) (PreH7 : (n ≠ (0 : Int))) (PreH8 : (k >= (0 : Int))) (PreH9 : (n >= (0 : Int))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 200)) (PreH12 : ((0 : Int) <= k)) (PreH13 : (k <= 6)) ,
  (PartitionCount n k (retval + retval_2))

noncomputable def count_partitions_return_wit_2 : Prop :=
  (
forall (n : Int) (k : Int) ,
forall (PreH1 : (n < k)) (PreH2 : (k ≠ 1)) (PreH3 : (k ≠ (0 : Int))) (PreH4 : (n ≠ (0 : Int))) (PreH5 : (n ≠ (0 : Int))) (PreH6 : (k >= (0 : Int))) (PreH7 : (n >= (0 : Int))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 200)) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k <= 6)) ,
  TT && emp 
|--
  “ (PartitionCount n k (0 : Int)) ”
  &&  emp
) ∨
(
forall (n : Int) (k : Int) ,
forall (PreH1 : (n < k)) (PreH2 : (k ≠ 1)) (PreH3 : (k ≠ (0 : Int))) (PreH4 : (n ≠ (0 : Int))) (PreH5 : (n ≠ (0 : Int))) (PreH6 : (k >= (0 : Int))) (PreH7 : (n >= (0 : Int))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 200)) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k <= 6)) ,
  TT && emp 
|--
  “ (PartitionCount n k (0 : Int)) ”
  &&  emp
)

noncomputable def count_partitions_return_wit_2_split_goal_1 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (n < k)) (PreH2 : (k ≠ 1)) (PreH3 : (k ≠ (0 : Int))) (PreH4 : (n ≠ (0 : Int))) (PreH5 : (n ≠ (0 : Int))) (PreH6 : (k >= (0 : Int))) (PreH7 : (n >= (0 : Int))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 200)) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k <= 6)) ,
  (PartitionCount n k (0 : Int))

noncomputable def count_partitions_return_wit_3 : Prop :=
  (
forall (n : Int) (k : Int) ,
forall (PreH1 : (k = 1)) (PreH2 : (k ≠ (0 : Int))) (PreH3 : (n ≠ (0 : Int))) (PreH4 : (n ≠ (0 : Int))) (PreH5 : (k >= (0 : Int))) (PreH6 : (n >= (0 : Int))) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 200)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 6)) ,
  TT && emp 
|--
  “ (PartitionCount n k 1) ”
  &&  emp
) ∨
(
forall (n : Int) (k : Int) ,
forall (PreH1 : (k = 1)) (PreH2 : (k ≠ (0 : Int))) (PreH3 : (n ≠ (0 : Int))) (PreH4 : (n ≠ (0 : Int))) (PreH5 : (k >= (0 : Int))) (PreH6 : (n >= (0 : Int))) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 200)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 6)) ,
  TT && emp 
|--
  “ (PartitionCount n 1 1) ”
  &&  emp
)

noncomputable def count_partitions_return_wit_3_split_goal_1 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (k = 1)) (PreH2 : (k ≠ (0 : Int))) (PreH3 : (n ≠ (0 : Int))) (PreH4 : (n ≠ (0 : Int))) (PreH5 : (k >= (0 : Int))) (PreH6 : (n >= (0 : Int))) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 200)) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 6)) ,
  (PartitionCount n 1 1)

noncomputable def count_partitions_return_wit_4 : Prop :=
  (
forall (n : Int) (k : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : (k ≠ (0 : Int))) (PreH3 : (n = (0 : Int))) (PreH4 : (k >= (0 : Int))) (PreH5 : (n >= (0 : Int))) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 200)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= 6)) ,
  TT && emp 
|--
  “ (PartitionCount n k (0 : Int)) ”
  &&  emp
) ∨
(
forall (n : Int) (k : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : (k ≠ (0 : Int))) (PreH3 : (n = (0 : Int))) (PreH4 : (k >= (0 : Int))) (PreH5 : (n >= (0 : Int))) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 200)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= 6)) ,
  TT && emp 
|--
  “ (PartitionCount (0 : Int) k (0 : Int)) ”
  &&  emp
)

noncomputable def count_partitions_return_wit_4_split_goal_1 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : (k ≠ (0 : Int))) (PreH3 : (n = (0 : Int))) (PreH4 : (k >= (0 : Int))) (PreH5 : (n >= (0 : Int))) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 200)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= 6)) ,
  (PartitionCount (0 : Int) k (0 : Int))

noncomputable def count_partitions_return_wit_5 : Prop :=
  (
forall (n : Int) (k : Int) ,
forall (PreH1 : (k = (0 : Int))) (PreH2 : (n ≠ (0 : Int))) (PreH3 : (n ≠ (0 : Int))) (PreH4 : (k >= (0 : Int))) (PreH5 : (n >= (0 : Int))) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 200)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= 6)) ,
  TT && emp 
|--
  “ (PartitionCount n k (0 : Int)) ”
  &&  emp
) ∨
(
forall (n : Int) (k : Int) ,
forall (PreH1 : (k = (0 : Int))) (PreH2 : (n ≠ (0 : Int))) (PreH3 : (n ≠ (0 : Int))) (PreH4 : (k >= (0 : Int))) (PreH5 : (n >= (0 : Int))) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 200)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= 6)) ,
  TT && emp 
|--
  “ (PartitionCount n (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def count_partitions_return_wit_5_split_goal_1 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (k = (0 : Int))) (PreH2 : (n ≠ (0 : Int))) (PreH3 : (n ≠ (0 : Int))) (PreH4 : (k >= (0 : Int))) (PreH5 : (n >= (0 : Int))) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 200)) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= 6)) ,
  (PartitionCount n (0 : Int) (0 : Int))

noncomputable def count_partitions_return_wit_6 : Prop :=
  (
forall (n : Int) (k : Int) ,
forall (PreH1 : (k = (0 : Int))) (PreH2 : (n = (0 : Int))) (PreH3 : (k >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 200)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= 6)) ,
  TT && emp 
|--
  “ (PartitionCount n k 1) ”
  &&  emp
) ∨
(
forall (n : Int) (k : Int) ,
forall (PreH1 : (k = (0 : Int))) (PreH2 : (n = (0 : Int))) (PreH3 : (k >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 200)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= 6)) ,
  TT && emp 
|--
  “ (PartitionCount (0 : Int) (0 : Int) 1) ”
  &&  emp
)

noncomputable def count_partitions_return_wit_6_split_goal_1 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (k = (0 : Int))) (PreH2 : (n = (0 : Int))) (PreH3 : (k >= (0 : Int))) (PreH4 : (n >= (0 : Int))) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 200)) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= 6)) ,
  (PartitionCount (0 : Int) (0 : Int) 1)

noncomputable def count_partitions_partial_solve_wit_1 : Prop :=
  forall (n : Int) (k : Int) ,
forall (PreH1 : (n >= k)) (PreH2 : (k ≠ 1)) (PreH3 : (k ≠ (0 : Int))) (PreH4 : (n ≠ (0 : Int))) (PreH5 : (n ≠ (0 : Int))) (PreH6 : (k >= (0 : Int))) (PreH7 : (n >= (0 : Int))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 200)) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k <= 6)) ,
  TT && emp 
|--
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((n - 1) <= 200) ” &&
  “ ((0 : Int) <= (k - 1)) ” &&
  “ ((k - 1) <= 6) ” &&
  “ (n >= k) ” &&
  “ (k ≠ 1) ” &&
  “ (k ≠ (0 : Int)) ” &&
  “ (n ≠ (0 : Int)) ” &&
  “ (n ≠ (0 : Int)) ” &&
  “ (k >= (0 : Int)) ” &&
  “ (n >= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 6) ”
  &&  emp

noncomputable def count_partitions_partial_solve_wit_2 : Prop :=
  forall (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : (PartitionCount (n - 1) (k - 1) retval)) (PreH2 : (n >= k)) (PreH3 : (k ≠ 1)) (PreH4 : (k ≠ (0 : Int))) (PreH5 : (n ≠ (0 : Int))) (PreH6 : (n ≠ (0 : Int))) (PreH7 : (k >= (0 : Int))) (PreH8 : (n >= (0 : Int))) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 200)) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k <= 6)) ,
  TT && emp 
|--
  “ ((0 : Int) <= (n - k)) ” &&
  “ ((n - k) <= 200) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 6) ” &&
  “ (PartitionCount (n - 1) (k - 1) retval) ” &&
  “ (n >= k) ” &&
  “ (k ≠ 1) ” &&
  “ (k ≠ (0 : Int)) ” &&
  “ (n ≠ (0 : Int)) ” &&
  “ (n ≠ (0 : Int)) ” &&
  “ (k >= (0 : Int)) ” &&
  “ (n >= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 6) ”
  &&  emp


structure VC_Correct : Type where
  proof_of_count_partitions_safety_wit_1 : count_partitions_safety_wit_1
  proof_of_count_partitions_safety_wit_2 : count_partitions_safety_wit_2
  proof_of_count_partitions_safety_wit_3 : count_partitions_safety_wit_3
  proof_of_count_partitions_safety_wit_4 : count_partitions_safety_wit_4
  proof_of_count_partitions_safety_wit_5 : count_partitions_safety_wit_5
  proof_of_count_partitions_safety_wit_6 : count_partitions_safety_wit_6
  proof_of_count_partitions_safety_wit_7 : count_partitions_safety_wit_7
  proof_of_count_partitions_safety_wit_8 : count_partitions_safety_wit_8
  proof_of_count_partitions_safety_wit_9 : count_partitions_safety_wit_9
  proof_of_count_partitions_safety_wit_10 : count_partitions_safety_wit_10
  proof_of_count_partitions_safety_wit_11 : count_partitions_safety_wit_11
  proof_of_count_partitions_safety_wit_12 : count_partitions_safety_wit_12
  proof_of_count_partitions_safety_wit_13 : count_partitions_safety_wit_13
  proof_of_count_partitions_safety_wit_14 : count_partitions_safety_wit_14
  proof_of_count_partitions_safety_wit_15 : count_partitions_safety_wit_15
  proof_of_count_partitions_safety_wit_16 : count_partitions_safety_wit_16
  proof_of_count_partitions_safety_wit_17 : count_partitions_safety_wit_17
  proof_of_count_partitions_safety_wit_19 : count_partitions_safety_wit_19
  proof_of_count_partitions_safety_wit_20 : count_partitions_safety_wit_20
  proof_of_count_partitions_safety_wit_21 : count_partitions_safety_wit_21
  proof_of_count_partitions_safety_wit_22 : count_partitions_safety_wit_22
  proof_of_count_partitions_safety_wit_23 : count_partitions_safety_wit_23
  proof_of_count_partitions_partial_solve_wit_1 : count_partitions_partial_solve_wit_1
  proof_of_count_partitions_partial_solve_wit_2 : count_partitions_partial_solve_wit_2
  proof_of_count_partitions_safety_wit_18 : count_partitions_safety_wit_18
  proof_of_count_partitions_return_wit_1 : count_partitions_return_wit_1
  proof_of_count_partitions_return_wit_2 : count_partitions_return_wit_2
  proof_of_count_partitions_return_wit_3 : count_partitions_return_wit_3
  proof_of_count_partitions_return_wit_4 : count_partitions_return_wit_4
  proof_of_count_partitions_return_wit_5 : count_partitions_return_wit_5
  proof_of_count_partitions_return_wit_6 : count_partitions_return_wit_6

end SimpleC.EE.LLM_bench.NOIP.y2001.P1025.p1025_goal
