import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_lib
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

noncomputable def maxSumIncreasingSequence_safety_wit_1 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.undef_full ( &( "dp" ) ) 100000)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def maxSumIncreasingSequence_safety_wit_2 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.undef_full ( &( "dp" ) ) 100000)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def maxSumIncreasingSequence_safety_wit_3 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "ans" ) )) # Int |->_)
  ** (((( &( "dp" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) l (0 : Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) 1 100000)
  ** (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def maxSumIncreasingSequence_safety_wit_4 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full nums numsSize l)
  ** ((( &( "ans" ) )) # Int |-> ((Znth (0 : Int) l (0 : Int))))
  ** (((( &( "dp" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) l (0 : Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) 1 100000)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def maxSumIncreasingSequence_safety_wit_5 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH11 : (MSISDPTablePrefix l d i)) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "j" ) )) # Int |->_)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) (d ++ ((Znth i l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
  ** (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def maxSumIncreasingSequence_safety_wit_6 : Prop :=
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000))) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH15 : (MSISInnerProgress l d i j)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int)))) ”
) ∨
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000))) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH15 : (MSISInnerProgress l d i j)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int)))) ”
)

noncomputable def maxSumIncreasingSequence_safety_wit_6_split_goal_1 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000))) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH15 : (MSISInnerProgress l d i j)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int))) <= INT_MAX) ”

noncomputable def maxSumIncreasingSequence_safety_wit_6_split_goal_2 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000))) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH15 : (MSISInnerProgress l d i j)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int)))) ”

noncomputable def maxSumIncreasingSequence_safety_wit_7 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int))) > (Znth (i - (0 : Int)) d (0 : Int)))) (PreH2 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = numsSize)) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= (i * 10000))) (PreH13 : (MSISBestSoFar l i ans)) (PreH14 : (((@Zlength Int) (d)) = (i + 1))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH16 : (MSISInnerProgress l d i j)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full ( &( "dp" ) ) (i + 1) ((@replace_Znth Int) (i) (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int)))) (d)))
  ** (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def maxSumIncreasingSequence_safety_wit_8 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int))) > (Znth (i - (0 : Int)) d (0 : Int)))) (PreH2 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = numsSize)) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= (i * 10000))) (PreH13 : (MSISBestSoFar l i ans)) (PreH14 : (((@Zlength Int) (d)) = (i + 1))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH16 : (MSISInnerProgress l d i j)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full ( &( "dp" ) ) (i + 1) ((@replace_Znth Int) (i) (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int)))) (d)))
  ** (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def maxSumIncreasingSequence_safety_wit_9 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int))) <= (Znth (i - (0 : Int)) d (0 : Int)))) (PreH2 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = numsSize)) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= (i * 10000))) (PreH13 : (MSISBestSoFar l i ans)) (PreH14 : (((@Zlength Int) (d)) = (i + 1))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH16 : (MSISInnerProgress l d i j)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def maxSumIncreasingSequence_safety_wit_10 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int))) <= (Znth (i - (0 : Int)) d (0 : Int)))) (PreH2 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = numsSize)) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= (i * 10000))) (PreH13 : (MSISBestSoFar l i ans)) (PreH14 : (((@Zlength Int) (d)) = (i + 1))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH16 : (MSISInnerProgress l d i j)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def maxSumIncreasingSequence_safety_wit_11 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) >= (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000))) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH15 : (MSISInnerProgress l d i j)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def maxSumIncreasingSequence_safety_wit_12 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) >= (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000))) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH15 : (MSISInnerProgress l d i j)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def maxSumIncreasingSequence_safety_wit_13 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (MSISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH12 : (MSISDPTablePrefix l d (i + 1))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> ((Znth (i - (0 : Int)) d (0 : Int))))
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def maxSumIncreasingSequence_safety_wit_14 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (MSISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH12 : (MSISDPTablePrefix l d (i + 1))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> ((Znth (i - (0 : Int)) d (0 : Int))))
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def maxSumIncreasingSequence_safety_wit_15 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) <= ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (MSISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH12 : (MSISDPTablePrefix l d (i + 1))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def maxSumIncreasingSequence_safety_wit_16 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) <= ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (MSISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH12 : (MSISDPTablePrefix l d (i + 1))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def maxSumIncreasingSequence_entail_wit_1 : Prop :=
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full nums numsSize l)
  ** (((( &( "dp" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) l (0 : Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) 1 100000)
|--
  EX d : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= numsSize) ” &&
  “ (1 <= (Znth (0 : Int) l (0 : Int))) ” &&
  “ ((Znth (0 : Int) l (0 : Int)) <= (1 * 10000)) ” &&
  “ (((@Zlength Int) (d)) = 1) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISDPTablePrefix l d 1) ” &&
  “ (MSISBestSoFar l 1 (Znth (0 : Int) l (0 : Int))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) 1 d)
  ** (intArray.undef_seg ( &( "dp" ) ) 1 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) ,
forall (PreH1 : ((Znth (0 : Int) l (0 : Int)) <= INT_MAX)) (PreH2 : ((Znth (0 : Int) l (0 : Int)) >= INT_MIN)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH7 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (((( &( "dp" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) l (0 : Int))))
|--
  EX d : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= numsSize) ” &&
  “ (1 <= (Znth (0 : Int) l (0 : Int))) ” &&
  “ ((Znth (0 : Int) l (0 : Int)) <= (1 * 10000)) ” &&
  “ (((@Zlength Int) (d)) = 1) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISDPTablePrefix l d 1) ” &&
  “ (MSISBestSoFar l 1 (Znth (0 : Int) l (0 : Int))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.seg ( &( "dp" ) ) (0 : Int) 1 d)
)

noncomputable def maxSumIncreasingSequence_entail_wit_2 : Prop :=
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH11 : (MSISDPTablePrefix l d i)) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) (d ++ ((Znth i l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
  ** (intArray.full nums numsSize l)
|--
  EX d_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= (i * 10000)) ” &&
  “ (MSISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d_2 (0 : Int))) ∧ ((Znth k d_2 (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISInnerProgress l d_2 i (0 : Int)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH11 : (MSISDPTablePrefix l d i)) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (MSISInnerProgress l (d ++ ((Znth i l (0 : Int)) :: (@List.nil Int))) i (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k (d ++ ((Znth i l (0 : Int)) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (d ++ ((Znth i l (0 : Int)) :: (@List.nil Int))) (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (((@Zlength Int) ((d ++ ((Znth i l (0 : Int)) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def maxSumIncreasingSequence_entail_wit_2_split_goal_1 : Prop :=
  forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH11 : (MSISDPTablePrefix l d i)) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (MSISInnerProgress l (d ++ ((Znth i l (0 : Int)) :: (@List.nil Int))) i (0 : Int))

noncomputable def maxSumIncreasingSequence_entail_wit_2_split_goal_2 : Prop :=
  forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH11 : (MSISDPTablePrefix l d i)) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k (d ++ ((Znth i l (0 : Int)) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (d ++ ((Znth i l (0 : Int)) :: (@List.nil Int))) (0 : Int)) <= ((k + 1) * 10000))))

noncomputable def maxSumIncreasingSequence_entail_wit_2_split_goal_3 : Prop :=
  forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH11 : (MSISDPTablePrefix l d i)) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (((@Zlength Int) ((d ++ ((Znth i l (0 : Int)) :: (@List.nil Int))))) = (i + 1))

noncomputable def maxSumIncreasingSequence_entail_wit_3_1 : Prop :=
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int))) > (Znth (i - (0 : Int)) d (0 : Int)))) (PreH2 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = numsSize)) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= (i * 10000))) (PreH13 : (MSISBestSoFar l i ans)) (PreH14 : (((@Zlength Int) (d)) = (i + 1))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH16 : (MSISInnerProgress l d i j)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full ( &( "dp" ) ) (i + 1) ((@replace_Znth Int) (i) (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int)))) (d)))
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  EX d_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= (i * 10000)) ” &&
  “ (MSISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d_2 (0 : Int))) ∧ ((Znth k d_2 (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISInnerProgress l d_2 i (j + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int))) > (Znth (i - (0 : Int)) d (0 : Int)))) (PreH2 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = numsSize)) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= (i * 10000))) (PreH13 : (MSISBestSoFar l i ans)) (PreH14 : (((@Zlength Int) (d)) = (i + 1))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH16 : (MSISInnerProgress l d i j)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full ( &( "dp" ) ) (i + 1) ((@replace_Znth Int) (i) (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int)))) (d)))
|--
  EX d_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= (i * 10000)) ” &&
  “ (MSISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d_2 (0 : Int))) ∧ ((Znth k d_2 (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISInnerProgress l d_2 i (j + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d_2)
)

noncomputable def maxSumIncreasingSequence_entail_wit_3_2 : Prop :=
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int))) <= (Znth (i - (0 : Int)) d (0 : Int)))) (PreH2 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = numsSize)) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= (i * 10000))) (PreH13 : (MSISBestSoFar l i ans)) (PreH14 : (((@Zlength Int) (d)) = (i + 1))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH16 : (MSISInnerProgress l d i j)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  EX d_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= (i * 10000)) ” &&
  “ (MSISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d_2 (0 : Int))) ∧ ((Znth k d_2 (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISInnerProgress l d_2 i (j + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int))) <= (Znth (i - (0 : Int)) d (0 : Int)))) (PreH2 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = numsSize)) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= (i * 10000))) (PreH13 : (MSISBestSoFar l i ans)) (PreH14 : (((@Zlength Int) (d)) = (i + 1))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH16 : (MSISInnerProgress l d i j)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (MSISInnerProgress l d i (j + 1)) ”
  &&  emp
)

noncomputable def maxSumIncreasingSequence_entail_wit_3_2_split_goal_1 : Prop :=
  forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int))) <= (Znth (i - (0 : Int)) d (0 : Int)))) (PreH2 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = numsSize)) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= (i * 10000))) (PreH13 : (MSISBestSoFar l i ans)) (PreH14 : (((@Zlength Int) (d)) = (i + 1))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH16 : (MSISInnerProgress l d i j)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (MSISInnerProgress l d i (j + 1))

noncomputable def maxSumIncreasingSequence_entail_wit_3_3 : Prop :=
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) >= (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000))) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH15 : (MSISInnerProgress l d i j)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  EX d_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= (i * 10000)) ” &&
  “ (MSISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d_2 (0 : Int))) ∧ ((Znth k d_2 (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISInnerProgress l d_2 i (j + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) >= (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000))) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH15 : (MSISInnerProgress l d i j)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (MSISInnerProgress l d i (j + 1)) ”
  &&  emp
)

noncomputable def maxSumIncreasingSequence_entail_wit_3_3_split_goal_1 : Prop :=
  forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) >= (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000))) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH15 : (MSISInnerProgress l d i j)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (MSISInnerProgress l d i (j + 1))

noncomputable def maxSumIncreasingSequence_entail_wit_4 : Prop :=
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= ans)) (PreH10 : (ans <= (i * 10000))) (PreH11 : (MSISBestSoFar l i ans)) (PreH12 : (((@Zlength Int) (d)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH14 : (MSISInnerProgress l d i j)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  EX d_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= (i * 10000)) ” &&
  “ (MSISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d_2 (0 : Int))) ∧ ((Znth k d_2 (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISDPTablePrefix l d_2 (i + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= ans)) (PreH10 : (ans <= (i * 10000))) (PreH11 : (MSISBestSoFar l i ans)) (PreH12 : (((@Zlength Int) (d)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH14 : (MSISInnerProgress l d i j)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (MSISDPTablePrefix l d (i + 1)) ”
  &&  emp
)

noncomputable def maxSumIncreasingSequence_entail_wit_4_split_goal_1 : Prop :=
  forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= ans)) (PreH10 : (ans <= (i * 10000))) (PreH11 : (MSISBestSoFar l i ans)) (PreH12 : (((@Zlength Int) (d)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH14 : (MSISInnerProgress l d i j)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (MSISDPTablePrefix l d (i + 1))

noncomputable def maxSumIncreasingSequence_entail_wit_5_1 : Prop :=
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (MSISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH12 : (MSISDPTablePrefix l d (i + 1))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  EX d_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= numsSize) ” &&
  “ (1 <= (Znth (i - (0 : Int)) d (0 : Int))) ” &&
  “ ((Znth (i - (0 : Int)) d (0 : Int)) <= ((i + 1) * 10000)) ” &&
  “ (((@Zlength Int) (d_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d_2 (0 : Int))) ∧ ((Znth k d_2 (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISDPTablePrefix l d_2 (i + 1)) ” &&
  “ (MSISBestSoFar l (i + 1) (Znth (i - (0 : Int)) d (0 : Int))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (MSISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH12 : (MSISDPTablePrefix l d (i + 1))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (MSISBestSoFar l (i + 1) (Znth (i - (0 : Int)) d (0 : Int))) ”
  &&  emp
)

noncomputable def maxSumIncreasingSequence_entail_wit_5_1_split_goal_1 : Prop :=
  forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (MSISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH12 : (MSISDPTablePrefix l d (i + 1))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (MSISBestSoFar l (i + 1) (Znth (i - (0 : Int)) d (0 : Int)))

noncomputable def maxSumIncreasingSequence_entail_wit_5_2 : Prop :=
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) <= ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (MSISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH12 : (MSISDPTablePrefix l d (i + 1))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  EX d_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= numsSize) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= ((i + 1) * 10000)) ” &&
  “ (((@Zlength Int) (d_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d_2 (0 : Int))) ∧ ((Znth k d_2 (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISDPTablePrefix l d_2 (i + 1)) ” &&
  “ (MSISBestSoFar l (i + 1) ans) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) <= ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (MSISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH12 : (MSISDPTablePrefix l d (i + 1))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (MSISBestSoFar l (i + 1) ans) ”
  &&  emp
)

noncomputable def maxSumIncreasingSequence_entail_wit_5_2_split_goal_1 : Prop :=
  forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) <= ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (MSISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH12 : (MSISDPTablePrefix l d (i + 1))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (MSISBestSoFar l (i + 1) ans)

noncomputable def maxSumIncreasingSequence_entail_wit_6 : Prop :=
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH11 : (MSISDPTablePrefix l d i)) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) i d)
  ** (intArray.undef_seg ( &( "dp" ) ) i 100000)
|--
  “ (MSISMaximum l ans) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.undef_full ( &( "dp" ) ) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH11 : (MSISDPTablePrefix l d i)) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) i d)
  ** (intArray.undef_seg ( &( "dp" ) ) i 100000)
|--
  “ (MSISMaximum l ans) ”
  &&  (intArray.undef_full ( &( "dp" ) ) 100000)
)

noncomputable def maxSumIncreasingSequence_entail_wit_6_split_goal_1 : Prop :=
  forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH11 : (MSISDPTablePrefix l d i)) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) i d)
  ** (intArray.undef_seg ( &( "dp" ) ) i 100000)
|--
  “ (MSISMaximum l ans) ”

noncomputable def maxSumIncreasingSequence_entail_wit_6_split_goal_spatial : Prop :=
  forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH11 : (MSISDPTablePrefix l d i)) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) i d)
  ** (intArray.undef_seg ( &( "dp" ) ) i 100000)
|--
  (intArray.undef_full ( &( "dp" ) ) 100000)

noncomputable def maxSumIncreasingSequence_return_wit_1 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (ans : Int) ,
forall (PreH1 : (MSISMaximum l ans)) ,
  (intArray.full nums numsSize l)
|--
  “ (MSISMaximum l ans) ”
  &&  (intArray.full nums numsSize l)

noncomputable def maxSumIncreasingSequence_partial_solve_wit_1 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.undef_full ( &( "dp" ) ) 100000)
  ** (intArray.full nums numsSize l)
|--
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((nums + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) l (0 : Int))))
  ** (intArray.missing_i nums (0 : Int) (0 : Int) numsSize l)
  ** (intArray.undef_full ( &( "dp" ) ) 100000)

noncomputable def maxSumIncreasingSequence_partial_solve_wit_2 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full nums numsSize l)
  ** (intArray.undef_full ( &( "dp" ) ) 100000)
|--
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((( &( "dp" ) ) + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "dp" ) ) 1 100000)
  ** (intArray.full nums numsSize l)

noncomputable def maxSumIncreasingSequence_partial_solve_wit_3 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (((( &( "dp" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) l (0 : Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) 1 100000)
  ** (intArray.full nums numsSize l)
|--
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((nums + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) l (0 : Int))))
  ** (intArray.missing_i nums (0 : Int) (0 : Int) numsSize l)
  ** (((( &( "dp" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) l (0 : Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) 1 100000)

noncomputable def maxSumIncreasingSequence_partial_solve_wit_4 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH11 : (MSISDPTablePrefix l d i)) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) i d)
  ** (intArray.undef_seg ( &( "dp" ) ) i 100000)
|--
  “ (i < numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= i) ” &&
  “ (i <= numsSize) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= (i * 10000)) ” &&
  “ (((@Zlength Int) (d)) = i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISDPTablePrefix l d i) ” &&
  “ (MSISBestSoFar l i ans) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((nums + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i nums i (0 : Int) numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) i d)
  ** (intArray.undef_seg ( &( "dp" ) ) i 100000)

noncomputable def maxSumIncreasingSequence_partial_solve_wit_5 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH11 : (MSISDPTablePrefix l d i)) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) i d)
  ** (intArray.undef_seg ( &( "dp" ) ) i 100000)
|--
  “ (i < numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= i) ” &&
  “ (i <= numsSize) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= (i * 10000)) ” &&
  “ (((@Zlength Int) (d)) = i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISDPTablePrefix l d i) ” &&
  “ (MSISBestSoFar l i ans) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((( &( "dp" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
  ** (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) i d)

noncomputable def maxSumIncreasingSequence_partial_solve_wit_6 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (j < i)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= ans)) (PreH10 : (ans <= (i * 10000))) (PreH11 : (MSISBestSoFar l i ans)) (PreH12 : (((@Zlength Int) (d)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH14 : (MSISInnerProgress l d i j)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (j < i) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= (i * 10000)) ” &&
  “ (MSISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISInnerProgress l d i j) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((nums + (j * sizeof(INT)))) # Int |-> ((Znth j l (0 : Int))))
  ** (intArray.missing_i nums j (0 : Int) numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)

noncomputable def maxSumIncreasingSequence_partial_solve_wit_7 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (j < i)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= ans)) (PreH10 : (ans <= (i * 10000))) (PreH11 : (MSISBestSoFar l i ans)) (PreH12 : (((@Zlength Int) (d)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH14 : (MSISInnerProgress l d i j)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (j < i) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= (i * 10000)) ” &&
  “ (MSISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISInnerProgress l d i j) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((nums + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i nums i (0 : Int) numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)

noncomputable def maxSumIncreasingSequence_partial_solve_wit_8 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000))) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH15 : (MSISInnerProgress l d i j)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ ((Znth j l (0 : Int)) < (Znth i l (0 : Int))) ” &&
  “ (j < i) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= (i * 10000)) ” &&
  “ (MSISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISInnerProgress l d i j) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((( &( "dp" ) ) + (j * sizeof(INT)))) # Int |-> ((Znth (j - (0 : Int)) d (0 : Int))))
  ** (intArray.missing_i ( &( "dp" ) ) j (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)

noncomputable def maxSumIncreasingSequence_partial_solve_wit_9 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000))) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH15 : (MSISInnerProgress l d i j)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ ((Znth j l (0 : Int)) < (Znth i l (0 : Int))) ” &&
  “ (j < i) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= (i * 10000)) ” &&
  “ (MSISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISInnerProgress l d i j) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((nums + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i nums i (0 : Int) numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)

noncomputable def maxSumIncreasingSequence_partial_solve_wit_10 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000))) (PreH12 : (MSISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH15 : (MSISInnerProgress l d i j)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ ((Znth j l (0 : Int)) < (Znth i l (0 : Int))) ” &&
  “ (j < i) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= (i * 10000)) ” &&
  “ (MSISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISInnerProgress l d i j) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((( &( "dp" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth (i - (0 : Int)) d (0 : Int))))
  ** (intArray.missing_i ( &( "dp" ) ) i (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)

noncomputable def maxSumIncreasingSequence_partial_solve_wit_11 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int))) > (Znth (i - (0 : Int)) d (0 : Int)))) (PreH2 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = numsSize)) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= (i * 10000))) (PreH13 : (MSISBestSoFar l i ans)) (PreH14 : (((@Zlength Int) (d)) = (i + 1))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH16 : (MSISInnerProgress l d i j)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (((Znth (j - (0 : Int)) d (0 : Int)) + (Znth i l (0 : Int))) > (Znth (i - (0 : Int)) d (0 : Int))) ” &&
  “ ((Znth j l (0 : Int)) < (Znth i l (0 : Int))) ” &&
  “ (j < i) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= (i * 10000)) ” &&
  “ (MSISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISInnerProgress l d i j) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((( &( "dp" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "dp" ) ) i (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)

noncomputable def maxSumIncreasingSequence_partial_solve_wit_12 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) (PreH4 : (1 <= i)) (PreH5 : (i < numsSize)) (PreH6 : (1 <= ans)) (PreH7 : (ans <= (i * 10000))) (PreH8 : (MSISBestSoFar l i ans)) (PreH9 : (((@Zlength Int) (d)) = (i + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH11 : (MSISDPTablePrefix l d (i + 1))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= (i * 10000)) ” &&
  “ (MSISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISDPTablePrefix l d (i + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((( &( "dp" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth (i - (0 : Int)) d (0 : Int))))
  ** (intArray.missing_i ( &( "dp" ) ) i (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)

noncomputable def maxSumIncreasingSequence_partial_solve_wit_13 : Prop :=
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000))) (PreH9 : (MSISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000))))) (PreH12 : (MSISDPTablePrefix l d (i + 1))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ ((Znth (i - (0 : Int)) d (0 : Int)) > ans) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= (i * 10000)) ” &&
  “ (MSISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= ((k + 1) * 10000)))) ” &&
  “ (MSISDPTablePrefix l d (i + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((( &( "dp" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth (i - (0 : Int)) d (0 : Int))))
  ** (intArray.missing_i ( &( "dp" ) ) i (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)


structure VC_Correct : Type where
  proof_of_maxSumIncreasingSequence_safety_wit_1 : maxSumIncreasingSequence_safety_wit_1
  proof_of_maxSumIncreasingSequence_safety_wit_2 : maxSumIncreasingSequence_safety_wit_2
  proof_of_maxSumIncreasingSequence_safety_wit_3 : maxSumIncreasingSequence_safety_wit_3
  proof_of_maxSumIncreasingSequence_safety_wit_4 : maxSumIncreasingSequence_safety_wit_4
  proof_of_maxSumIncreasingSequence_safety_wit_5 : maxSumIncreasingSequence_safety_wit_5
  proof_of_maxSumIncreasingSequence_safety_wit_7 : maxSumIncreasingSequence_safety_wit_7
  proof_of_maxSumIncreasingSequence_safety_wit_8 : maxSumIncreasingSequence_safety_wit_8
  proof_of_maxSumIncreasingSequence_safety_wit_9 : maxSumIncreasingSequence_safety_wit_9
  proof_of_maxSumIncreasingSequence_safety_wit_10 : maxSumIncreasingSequence_safety_wit_10
  proof_of_maxSumIncreasingSequence_safety_wit_11 : maxSumIncreasingSequence_safety_wit_11
  proof_of_maxSumIncreasingSequence_safety_wit_12 : maxSumIncreasingSequence_safety_wit_12
  proof_of_maxSumIncreasingSequence_safety_wit_13 : maxSumIncreasingSequence_safety_wit_13
  proof_of_maxSumIncreasingSequence_safety_wit_14 : maxSumIncreasingSequence_safety_wit_14
  proof_of_maxSumIncreasingSequence_safety_wit_15 : maxSumIncreasingSequence_safety_wit_15
  proof_of_maxSumIncreasingSequence_safety_wit_16 : maxSumIncreasingSequence_safety_wit_16
  proof_of_maxSumIncreasingSequence_return_wit_1 : maxSumIncreasingSequence_return_wit_1
  proof_of_maxSumIncreasingSequence_partial_solve_wit_1 : maxSumIncreasingSequence_partial_solve_wit_1
  proof_of_maxSumIncreasingSequence_partial_solve_wit_2 : maxSumIncreasingSequence_partial_solve_wit_2
  proof_of_maxSumIncreasingSequence_partial_solve_wit_3 : maxSumIncreasingSequence_partial_solve_wit_3
  proof_of_maxSumIncreasingSequence_partial_solve_wit_4 : maxSumIncreasingSequence_partial_solve_wit_4
  proof_of_maxSumIncreasingSequence_partial_solve_wit_5 : maxSumIncreasingSequence_partial_solve_wit_5
  proof_of_maxSumIncreasingSequence_partial_solve_wit_6 : maxSumIncreasingSequence_partial_solve_wit_6
  proof_of_maxSumIncreasingSequence_partial_solve_wit_7 : maxSumIncreasingSequence_partial_solve_wit_7
  proof_of_maxSumIncreasingSequence_partial_solve_wit_8 : maxSumIncreasingSequence_partial_solve_wit_8
  proof_of_maxSumIncreasingSequence_partial_solve_wit_9 : maxSumIncreasingSequence_partial_solve_wit_9
  proof_of_maxSumIncreasingSequence_partial_solve_wit_10 : maxSumIncreasingSequence_partial_solve_wit_10
  proof_of_maxSumIncreasingSequence_partial_solve_wit_11 : maxSumIncreasingSequence_partial_solve_wit_11
  proof_of_maxSumIncreasingSequence_partial_solve_wit_12 : maxSumIncreasingSequence_partial_solve_wit_12
  proof_of_maxSumIncreasingSequence_partial_solve_wit_13 : maxSumIncreasingSequence_partial_solve_wit_13
  proof_of_maxSumIncreasingSequence_safety_wit_6 : maxSumIncreasingSequence_safety_wit_6
  proof_of_maxSumIncreasingSequence_entail_wit_1 : maxSumIncreasingSequence_entail_wit_1
  proof_of_maxSumIncreasingSequence_entail_wit_2 : maxSumIncreasingSequence_entail_wit_2
  proof_of_maxSumIncreasingSequence_entail_wit_3_1 : maxSumIncreasingSequence_entail_wit_3_1
  proof_of_maxSumIncreasingSequence_entail_wit_3_2 : maxSumIncreasingSequence_entail_wit_3_2
  proof_of_maxSumIncreasingSequence_entail_wit_3_3 : maxSumIncreasingSequence_entail_wit_3_3
  proof_of_maxSumIncreasingSequence_entail_wit_4 : maxSumIncreasingSequence_entail_wit_4
  proof_of_maxSumIncreasingSequence_entail_wit_5_1 : maxSumIncreasingSequence_entail_wit_5_1
  proof_of_maxSumIncreasingSequence_entail_wit_5_2 : maxSumIncreasingSequence_entail_wit_5_2
  proof_of_maxSumIncreasingSequence_entail_wit_6 : maxSumIncreasingSequence_entail_wit_6

end SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_goal
