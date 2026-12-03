import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal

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

noncomputable def median_partition_safety_wit_1 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (increasing xs)) (PreH8 : (increasing ys)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((( &( "lo" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def median_partition_safety_wit_2 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (increasing xs)) (PreH8 : (increasing ys)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((( &( "half" ) )) # Int |->_)
  ** ((( &( "hi" ) )) # Int |-> (m))
  ** ((( &( "lo" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((((m + n) + 1) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def median_partition_safety_wit_3 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (increasing xs)) (PreH8 : (increasing ys)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((( &( "half" ) )) # Int |->_)
  ** ((( &( "hi" ) )) # Int |-> (m))
  ** ((( &( "lo" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (((m + n) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((m + n) + 1)) ”

noncomputable def median_partition_safety_wit_4 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (increasing xs)) (PreH8 : (increasing ys)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((( &( "half" ) )) # Int |->_)
  ** ((( &( "hi" ) )) # Int |-> (m))
  ** ((( &( "lo" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((m + n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (m + n)) ”

noncomputable def median_partition_safety_wit_5 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (increasing xs)) (PreH8 : (increasing ys)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((( &( "half" ) )) # Int |->_)
  ** ((( &( "hi" ) )) # Int |-> (m))
  ** ((( &( "lo" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def median_partition_safety_wit_6 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (increasing xs)) (PreH8 : (increasing ys)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((( &( "half" ) )) # Int |->_)
  ** ((( &( "hi" ) )) # Int |-> (m))
  ** ((( &( "lo" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def median_partition_safety_wit_7 : Prop :=
  (
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= m)) (PreH20 : ((0 : Int) <= hi)) (PreH21 : (hi <= m)) (PreH22 : (lo <= (hi + 1))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : (SearchBounds xs ys lo hi)) (PreH27 : ((0 : Int) <= m)) (PreH28 : (m <= 100000)) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 100000)) (PreH31 : (1 <= (m + n))) (PreH32 : (m <= n)) (PreH33 : (increasing xs)) (PreH34 : (increasing ys)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((lo + (Z.quot (hi - lo) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + (Z.quot (hi - lo) 2))) ”
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= m)) (PreH20 : ((0 : Int) <= hi)) (PreH21 : (hi <= m)) (PreH22 : (lo <= (hi + 1))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : (SearchBounds xs ys lo hi)) (PreH27 : ((0 : Int) <= m)) (PreH28 : (m <= 100000)) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 100000)) (PreH31 : (1 <= (m + n))) (PreH32 : (m <= n)) (PreH33 : (increasing xs)) (PreH34 : (increasing ys)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((lo + (Z.quot (hi - lo) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + (Z.quot (hi - lo) 2))) ”
)

noncomputable def median_partition_safety_wit_7_split_goal_1 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= m)) (PreH20 : ((0 : Int) <= hi)) (PreH21 : (hi <= m)) (PreH22 : (lo <= (hi + 1))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : (SearchBounds xs ys lo hi)) (PreH27 : ((0 : Int) <= m)) (PreH28 : (m <= 100000)) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 100000)) (PreH31 : (1 <= (m + n))) (PreH32 : (m <= n)) (PreH33 : (increasing xs)) (PreH34 : (increasing ys)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((lo + (Z.quot (hi - lo) 2)) <= INT_MAX) ”

noncomputable def median_partition_safety_wit_7_split_goal_2 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= m)) (PreH20 : ((0 : Int) <= hi)) (PreH21 : (hi <= m)) (PreH22 : (lo <= (hi + 1))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : (SearchBounds xs ys lo hi)) (PreH27 : ((0 : Int) <= m)) (PreH28 : (m <= 100000)) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 100000)) (PreH31 : (1 <= (m + n))) (PreH32 : (m <= n)) (PreH33 : (increasing xs)) (PreH34 : (increasing ys)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((INT_MIN) <= (lo + (Z.quot (hi - lo) 2))) ”

noncomputable def median_partition_safety_wit_8 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= m)) (PreH20 : ((0 : Int) <= hi)) (PreH21 : (hi <= m)) (PreH22 : (lo <= (hi + 1))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : (SearchBounds xs ys lo hi)) (PreH27 : ((0 : Int) <= m)) (PreH28 : (m <= 100000)) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 100000)) (PreH31 : (1 <= (m + n))) (PreH32 : (m <= n)) (PreH33 : (increasing xs)) (PreH34 : (increasing ys)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (((hi - lo) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def median_partition_safety_wit_9 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= m)) (PreH20 : ((0 : Int) <= hi)) (PreH21 : (hi <= m)) (PreH22 : (lo <= (hi + 1))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : (SearchBounds xs ys lo hi)) (PreH27 : ((0 : Int) <= m)) (PreH28 : (m <= 100000)) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 100000)) (PreH31 : (1 <= (m + n))) (PreH32 : (m <= n)) (PreH33 : (increasing xs)) (PreH34 : (increasing ys)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((hi - lo) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (hi - lo)) ”

noncomputable def median_partition_safety_wit_10 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= m)) (PreH20 : ((0 : Int) <= hi)) (PreH21 : (hi <= m)) (PreH22 : (lo <= (hi + 1))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : (SearchBounds xs ys lo hi)) (PreH27 : ((0 : Int) <= m)) (PreH28 : (m <= 100000)) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 100000)) (PreH31 : (1 <= (m + n))) (PreH32 : (m <= n)) (PreH33 : (increasing xs)) (PreH34 : (increasing ys)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def median_partition_safety_wit_11 : Prop :=
  (
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= m)) (PreH20 : ((0 : Int) <= hi)) (PreH21 : (hi <= m)) (PreH22 : (lo <= (hi + 1))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : (SearchBounds xs ys lo hi)) (PreH27 : ((0 : Int) <= m)) (PreH28 : (m <= 100000)) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 100000)) (PreH31 : (1 <= (m + n))) (PreH32 : (m <= n)) (PreH33 : (increasing xs)) (PreH34 : (increasing ys)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> ((lo + (Z.quot (hi - lo) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((half - (lo + (Z.quot (hi - lo) 2))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (half - (lo + (Z.quot (hi - lo) 2)))) ”
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= m)) (PreH20 : ((0 : Int) <= hi)) (PreH21 : (hi <= m)) (PreH22 : (lo <= (hi + 1))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : (SearchBounds xs ys lo hi)) (PreH27 : ((0 : Int) <= m)) (PreH28 : (m <= 100000)) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 100000)) (PreH31 : (1 <= (m + n))) (PreH32 : (m <= n)) (PreH33 : (increasing xs)) (PreH34 : (increasing ys)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> ((lo + (Z.quot (hi - lo) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((half - (lo + (Z.quot (hi - lo) 2))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (half - (lo + (Z.quot (hi - lo) 2)))) ”
)

noncomputable def median_partition_safety_wit_11_split_goal_1 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= m)) (PreH20 : ((0 : Int) <= hi)) (PreH21 : (hi <= m)) (PreH22 : (lo <= (hi + 1))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : (SearchBounds xs ys lo hi)) (PreH27 : ((0 : Int) <= m)) (PreH28 : (m <= 100000)) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 100000)) (PreH31 : (1 <= (m + n))) (PreH32 : (m <= n)) (PreH33 : (increasing xs)) (PreH34 : (increasing ys)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> ((lo + (Z.quot (hi - lo) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((half - (lo + (Z.quot (hi - lo) 2))) <= INT_MAX) ”

noncomputable def median_partition_safety_wit_11_split_goal_2 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= m)) (PreH20 : ((0 : Int) <= hi)) (PreH21 : (hi <= m)) (PreH22 : (lo <= (hi + 1))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : (SearchBounds xs ys lo hi)) (PreH27 : ((0 : Int) <= m)) (PreH28 : (m <= 100000)) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 100000)) (PreH31 : (1 <= (m + n))) (PreH32 : (m <= n)) (PreH33 : (increasing xs)) (PreH34 : (increasing ys)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> ((lo + (Z.quot (hi - lo) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((INT_MIN) <= (half - (lo + (Z.quot (hi - lo) 2)))) ”

noncomputable def median_partition_safety_wit_12 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (((@Zlength Int) (xs)) = m)) (PreH8 : (((@Zlength Int) (ys)) = n)) (PreH9 : (increasing xs)) (PreH10 : (increasing ys)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH13 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH14 : ((Z.rem (m + n) 2) <= 1)) (PreH15 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH16 : (half = (Z.quot ((m + n) + 1) 2))) (PreH17 : (1 <= half)) (PreH18 : (m <= half)) (PreH19 : (half <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= m)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= n)) (PreH24 : ((i + j) = half)) (PreH25 : ((0 : Int) <= lo)) (PreH26 : (lo <= hi)) (PreH27 : (hi <= m)) (PreH28 : (lo <= i)) (PreH29 : (i <= hi)) (PreH30 : (SearchBounds xs ys lo hi)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def median_partition_safety_wit_13 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (i > (0 : Int))) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= (m + n))) (PreH8 : (m <= n)) (PreH9 : (((@Zlength Int) (xs)) = m)) (PreH10 : (((@Zlength Int) (ys)) = n)) (PreH11 : (increasing xs)) (PreH12 : (increasing ys)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH15 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH16 : ((Z.rem (m + n) 2) <= 1)) (PreH17 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH18 : (half = (Z.quot ((m + n) + 1) 2))) (PreH19 : (1 <= half)) (PreH20 : (m <= half)) (PreH21 : (half <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= m)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= n)) (PreH26 : ((i + j) = half)) (PreH27 : ((0 : Int) <= lo)) (PreH28 : (lo <= hi)) (PreH29 : (hi <= m)) (PreH30 : (lo <= i)) (PreH31 : (i <= hi)) (PreH32 : (SearchBounds xs ys lo hi)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ False ”

noncomputable def median_partition_safety_wit_14 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j < n)) (PreH2 : (i > (0 : Int))) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= (m + n))) (PreH8 : (m <= n)) (PreH9 : (((@Zlength Int) (xs)) = m)) (PreH10 : (((@Zlength Int) (ys)) = n)) (PreH11 : (increasing xs)) (PreH12 : (increasing ys)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH15 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH16 : ((Z.rem (m + n) 2) <= 1)) (PreH17 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH18 : (half = (Z.quot ((m + n) + 1) 2))) (PreH19 : (1 <= half)) (PreH20 : (m <= half)) (PreH21 : (half <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= m)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= n)) (PreH26 : ((i + j) = half)) (PreH27 : ((0 : Int) <= lo)) (PreH28 : (lo <= hi)) (PreH29 : (hi <= m)) (PreH30 : (lo <= i)) (PreH31 : (i <= hi)) (PreH32 : (SearchBounds xs ys lo hi)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def median_partition_safety_wit_15 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j < n)) (PreH2 : (i > (0 : Int))) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= (m + n))) (PreH8 : (m <= n)) (PreH9 : (((@Zlength Int) (xs)) = m)) (PreH10 : (((@Zlength Int) (ys)) = n)) (PreH11 : (increasing xs)) (PreH12 : (increasing ys)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH15 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH16 : ((Z.rem (m + n) 2) <= 1)) (PreH17 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH18 : (half = (Z.quot ((m + n) + 1) 2))) (PreH19 : (1 <= half)) (PreH20 : (m <= half)) (PreH21 : (half <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= m)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= n)) (PreH26 : ((i + j) = half)) (PreH27 : ((0 : Int) <= lo)) (PreH28 : (lo <= hi)) (PreH29 : (hi <= m)) (PreH30 : (lo <= i)) (PreH31 : (i <= hi)) (PreH32 : (SearchBounds xs ys lo hi)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def median_partition_safety_wit_16 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) > (Znth j ys (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (i > (0 : Int))) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= (m + n))) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (xs)) = m)) (PreH11 : (((@Zlength Int) (ys)) = n)) (PreH12 : (increasing xs)) (PreH13 : (increasing ys)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH16 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH17 : ((Z.rem (m + n) 2) <= 1)) (PreH18 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH19 : (half = (Z.quot ((m + n) + 1) 2))) (PreH20 : (1 <= half)) (PreH21 : (m <= half)) (PreH22 : (half <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= m)) (PreH25 : ((0 : Int) <= j)) (PreH26 : (j <= n)) (PreH27 : ((i + j) = half)) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= hi)) (PreH30 : (hi <= m)) (PreH31 : (lo <= i)) (PreH32 : (i <= hi)) (PreH33 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def median_partition_safety_wit_17 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) > (Znth j ys (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (i > (0 : Int))) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= (m + n))) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (xs)) = m)) (PreH11 : (((@Zlength Int) (ys)) = n)) (PreH12 : (increasing xs)) (PreH13 : (increasing ys)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH16 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH17 : ((Z.rem (m + n) 2) <= 1)) (PreH18 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH19 : (half = (Z.quot ((m + n) + 1) 2))) (PreH20 : (1 <= half)) (PreH21 : (m <= half)) (PreH22 : (half <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= m)) (PreH25 : ((0 : Int) <= j)) (PreH26 : (j <= n)) (PreH27 : ((i + j) = half)) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= hi)) (PreH30 : (hi <= m)) (PreH31 : (lo <= i)) (PreH32 : (i <= hi)) (PreH33 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def median_partition_safety_wit_18 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i <= (0 : Int))) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : (1 <= half)) (PreH19 : (m <= half)) (PreH20 : (half <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= m)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= n)) (PreH25 : ((i + j) = half)) (PreH26 : ((0 : Int) <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= m)) (PreH29 : (lo <= i)) (PreH30 : (i <= hi)) (PreH31 : (SearchBounds xs ys lo hi)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def median_partition_safety_wit_19 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (i > (0 : Int))) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= (m + n))) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (xs)) = m)) (PreH11 : (((@Zlength Int) (ys)) = n)) (PreH12 : (increasing xs)) (PreH13 : (increasing ys)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH16 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH17 : ((Z.rem (m + n) 2) <= 1)) (PreH18 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH19 : (half = (Z.quot ((m + n) + 1) 2))) (PreH20 : (1 <= half)) (PreH21 : (m <= half)) (PreH22 : (half <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= m)) (PreH25 : ((0 : Int) <= j)) (PreH26 : (j <= n)) (PreH27 : ((i + j) = half)) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= hi)) (PreH30 : (hi <= m)) (PreH31 : (lo <= i)) (PreH32 : (i <= hi)) (PreH33 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def median_partition_safety_wit_20 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (i <= (0 : Int))) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= (m + n))) (PreH8 : (m <= n)) (PreH9 : (((@Zlength Int) (xs)) = m)) (PreH10 : (((@Zlength Int) (ys)) = n)) (PreH11 : (increasing xs)) (PreH12 : (increasing ys)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH15 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH16 : ((Z.rem (m + n) 2) <= 1)) (PreH17 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH18 : (half = (Z.quot ((m + n) + 1) 2))) (PreH19 : (1 <= half)) (PreH20 : (m <= half)) (PreH21 : (half <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= m)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= n)) (PreH26 : ((i + j) = half)) (PreH27 : ((0 : Int) <= lo)) (PreH28 : (lo <= hi)) (PreH29 : (hi <= m)) (PreH30 : (lo <= i)) (PreH31 : (i <= hi)) (PreH32 : (SearchBounds xs ys lo hi)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ False ”

noncomputable def median_partition_safety_wit_21 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (j > (0 : Int))) (PreH3 : (i <= (0 : Int))) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= (m + n))) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (xs)) = m)) (PreH11 : (((@Zlength Int) (ys)) = n)) (PreH12 : (increasing xs)) (PreH13 : (increasing ys)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH16 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH17 : ((Z.rem (m + n) 2) <= 1)) (PreH18 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH19 : (half = (Z.quot ((m + n) + 1) 2))) (PreH20 : (1 <= half)) (PreH21 : (m <= half)) (PreH22 : (half <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= m)) (PreH25 : ((0 : Int) <= j)) (PreH26 : (j <= n)) (PreH27 : ((i + j) = half)) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= hi)) (PreH30 : (hi <= m)) (PreH31 : (lo <= i)) (PreH32 : (i <= hi)) (PreH33 : (SearchBounds xs ys lo hi)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def median_partition_safety_wit_22 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (j > (0 : Int))) (PreH3 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH4 : (j < n)) (PreH5 : (i > (0 : Int))) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 100000)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100000)) (PreH10 : (1 <= (m + n))) (PreH11 : (m <= n)) (PreH12 : (((@Zlength Int) (xs)) = m)) (PreH13 : (((@Zlength Int) (ys)) = n)) (PreH14 : (increasing xs)) (PreH15 : (increasing ys)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH18 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH19 : ((Z.rem (m + n) 2) <= 1)) (PreH20 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH21 : (half = (Z.quot ((m + n) + 1) 2))) (PreH22 : (1 <= half)) (PreH23 : (m <= half)) (PreH24 : (half <= n)) (PreH25 : ((0 : Int) <= i)) (PreH26 : (i <= m)) (PreH27 : ((0 : Int) <= j)) (PreH28 : (j <= n)) (PreH29 : ((i + j) = half)) (PreH30 : ((0 : Int) <= lo)) (PreH31 : (lo <= hi)) (PreH32 : (hi <= m)) (PreH33 : (lo <= i)) (PreH34 : (i <= hi)) (PreH35 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def median_partition_safety_wit_23 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (j > (0 : Int))) (PreH3 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH4 : (j < n)) (PreH5 : (i > (0 : Int))) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 100000)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100000)) (PreH10 : (1 <= (m + n))) (PreH11 : (m <= n)) (PreH12 : (((@Zlength Int) (xs)) = m)) (PreH13 : (((@Zlength Int) (ys)) = n)) (PreH14 : (increasing xs)) (PreH15 : (increasing ys)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH18 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH19 : ((Z.rem (m + n) 2) <= 1)) (PreH20 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH21 : (half = (Z.quot ((m + n) + 1) 2))) (PreH22 : (1 <= half)) (PreH23 : (m <= half)) (PreH24 : (half <= n)) (PreH25 : ((0 : Int) <= i)) (PreH26 : (i <= m)) (PreH27 : ((0 : Int) <= j)) (PreH28 : (j <= n)) (PreH29 : ((i + j) = half)) (PreH30 : ((0 : Int) <= lo)) (PreH31 : (lo <= hi)) (PreH32 : (hi <= m)) (PreH33 : (lo <= i)) (PreH34 : (i <= hi)) (PreH35 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def median_partition_safety_wit_24 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (j > (0 : Int))) (PreH3 : (i <= (0 : Int))) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= (m + n))) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (xs)) = m)) (PreH11 : (((@Zlength Int) (ys)) = n)) (PreH12 : (increasing xs)) (PreH13 : (increasing ys)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH16 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH17 : ((Z.rem (m + n) 2) <= 1)) (PreH18 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH19 : (half = (Z.quot ((m + n) + 1) 2))) (PreH20 : (1 <= half)) (PreH21 : (m <= half)) (PreH22 : (half <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= m)) (PreH25 : ((0 : Int) <= j)) (PreH26 : (j <= n)) (PreH27 : ((i + j) = half)) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= hi)) (PreH30 : (hi <= m)) (PreH31 : (lo <= i)) (PreH32 : (i <= hi)) (PreH33 : (SearchBounds xs ys lo hi)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def median_partition_safety_wit_25 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (j - 1) ys (0 : Int)) > (Znth i xs (0 : Int)))) (PreH2 : (i < m)) (PreH3 : (j > (0 : Int))) (PreH4 : (i <= (0 : Int))) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= (m + n))) (PreH10 : (m <= n)) (PreH11 : (((@Zlength Int) (xs)) = m)) (PreH12 : (((@Zlength Int) (ys)) = n)) (PreH13 : (increasing xs)) (PreH14 : (increasing ys)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH17 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH18 : ((Z.rem (m + n) 2) <= 1)) (PreH19 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH20 : (half = (Z.quot ((m + n) + 1) 2))) (PreH21 : (1 <= half)) (PreH22 : (m <= half)) (PreH23 : (half <= n)) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= m)) (PreH26 : ((0 : Int) <= j)) (PreH27 : (j <= n)) (PreH28 : ((i + j) = half)) (PreH29 : ((0 : Int) <= lo)) (PreH30 : (lo <= hi)) (PreH31 : (hi <= m)) (PreH32 : (lo <= i)) (PreH33 : (i <= hi)) (PreH34 : (SearchBounds xs ys lo hi)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def median_partition_safety_wit_26 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (j - 1) ys (0 : Int)) > (Znth i xs (0 : Int)))) (PreH2 : (i < m)) (PreH3 : (j > (0 : Int))) (PreH4 : (i <= (0 : Int))) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= (m + n))) (PreH10 : (m <= n)) (PreH11 : (((@Zlength Int) (xs)) = m)) (PreH12 : (((@Zlength Int) (ys)) = n)) (PreH13 : (increasing xs)) (PreH14 : (increasing ys)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH17 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH18 : ((Z.rem (m + n) 2) <= 1)) (PreH19 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH20 : (half = (Z.quot ((m + n) + 1) 2))) (PreH21 : (1 <= half)) (PreH22 : (m <= half)) (PreH23 : (half <= n)) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= m)) (PreH26 : ((0 : Int) <= j)) (PreH27 : (j <= n)) (PreH28 : ((i + j) = half)) (PreH29 : ((0 : Int) <= lo)) (PreH30 : (lo <= hi)) (PreH31 : (hi <= m)) (PreH32 : (lo <= i)) (PreH33 : (i <= hi)) (PreH34 : (SearchBounds xs ys lo hi)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def median_partition_safety_wit_27 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (j - 1) ys (0 : Int)) > (Znth i xs (0 : Int)))) (PreH2 : (i < m)) (PreH3 : (j > (0 : Int))) (PreH4 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH5 : (j < n)) (PreH6 : (i > (0 : Int))) (PreH7 : ((0 : Int) <= m)) (PreH8 : (m <= 100000)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 100000)) (PreH11 : (1 <= (m + n))) (PreH12 : (m <= n)) (PreH13 : (((@Zlength Int) (xs)) = m)) (PreH14 : (((@Zlength Int) (ys)) = n)) (PreH15 : (increasing xs)) (PreH16 : (increasing ys)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH19 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH20 : ((Z.rem (m + n) 2) <= 1)) (PreH21 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH22 : (half = (Z.quot ((m + n) + 1) 2))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= m)) (PreH28 : ((0 : Int) <= j)) (PreH29 : (j <= n)) (PreH30 : ((i + j) = half)) (PreH31 : ((0 : Int) <= lo)) (PreH32 : (lo <= hi)) (PreH33 : (hi <= m)) (PreH34 : (lo <= i)) (PreH35 : (i <= hi)) (PreH36 : (SearchBounds xs ys lo hi)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def median_partition_safety_wit_28 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (j - 1) ys (0 : Int)) > (Znth i xs (0 : Int)))) (PreH2 : (i < m)) (PreH3 : (j > (0 : Int))) (PreH4 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH5 : (j < n)) (PreH6 : (i > (0 : Int))) (PreH7 : ((0 : Int) <= m)) (PreH8 : (m <= 100000)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 100000)) (PreH11 : (1 <= (m + n))) (PreH12 : (m <= n)) (PreH13 : (((@Zlength Int) (xs)) = m)) (PreH14 : (((@Zlength Int) (ys)) = n)) (PreH15 : (increasing xs)) (PreH16 : (increasing ys)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH19 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH20 : ((Z.rem (m + n) 2) <= 1)) (PreH21 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH22 : (half = (Z.quot ((m + n) + 1) 2))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= m)) (PreH28 : ((0 : Int) <= j)) (PreH29 : (j <= n)) (PreH30 : ((i + j) = half)) (PreH31 : ((0 : Int) <= lo)) (PreH32 : (lo <= hi)) (PreH33 : (hi <= m)) (PreH34 : (lo <= i)) (PreH35 : (i <= hi)) (PreH36 : (SearchBounds xs ys lo hi)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def median_partition_safety_wit_29 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (j > (0 : Int))) (PreH3 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH4 : (j < n)) (PreH5 : (i > (0 : Int))) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 100000)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100000)) (PreH10 : (1 <= (m + n))) (PreH11 : (m <= n)) (PreH12 : (((@Zlength Int) (xs)) = m)) (PreH13 : (((@Zlength Int) (ys)) = n)) (PreH14 : (increasing xs)) (PreH15 : (increasing ys)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH18 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH19 : ((Z.rem (m + n) 2) <= 1)) (PreH20 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH21 : (half = (Z.quot ((m + n) + 1) 2))) (PreH22 : (1 <= half)) (PreH23 : (m <= half)) (PreH24 : (half <= n)) (PreH25 : ((0 : Int) <= i)) (PreH26 : (i <= m)) (PreH27 : ((0 : Int) <= j)) (PreH28 : (j <= n)) (PreH29 : ((i + j) = half)) (PreH30 : ((0 : Int) <= lo)) (PreH31 : (lo <= hi)) (PreH32 : (hi <= m)) (PreH33 : (lo <= i)) (PreH34 : (i <= hi)) (PreH35 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def median_partition_safety_wit_30 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (j > (0 : Int))) (PreH3 : (i <= (0 : Int))) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= (m + n))) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (xs)) = m)) (PreH11 : (((@Zlength Int) (ys)) = n)) (PreH12 : (increasing xs)) (PreH13 : (increasing ys)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH16 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH17 : ((Z.rem (m + n) 2) <= 1)) (PreH18 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH19 : (half = (Z.quot ((m + n) + 1) 2))) (PreH20 : (1 <= half)) (PreH21 : (m <= half)) (PreH22 : (half <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= m)) (PreH25 : ((0 : Int) <= j)) (PreH26 : (j <= n)) (PreH27 : ((i + j) = half)) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= hi)) (PreH30 : (hi <= m)) (PreH31 : (lo <= i)) (PreH32 : (i <= hi)) (PreH33 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def median_partition_safety_wit_31 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (i > (0 : Int))) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= (m + n))) (PreH10 : (m <= n)) (PreH11 : (((@Zlength Int) (xs)) = m)) (PreH12 : (((@Zlength Int) (ys)) = n)) (PreH13 : (increasing xs)) (PreH14 : (increasing ys)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH17 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH18 : ((Z.rem (m + n) 2) <= 1)) (PreH19 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH20 : (half = (Z.quot ((m + n) + 1) 2))) (PreH21 : (1 <= half)) (PreH22 : (m <= half)) (PreH23 : (half <= n)) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= m)) (PreH26 : ((0 : Int) <= j)) (PreH27 : (j <= n)) (PreH28 : ((i + j) = half)) (PreH29 : ((0 : Int) <= lo)) (PreH30 : (lo <= hi)) (PreH31 : (hi <= m)) (PreH32 : (lo <= i)) (PreH33 : (i <= hi)) (PreH34 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def median_partition_safety_wit_32 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH2 : (i < m)) (PreH3 : (j > (0 : Int))) (PreH4 : (i <= (0 : Int))) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= (m + n))) (PreH10 : (m <= n)) (PreH11 : (((@Zlength Int) (xs)) = m)) (PreH12 : (((@Zlength Int) (ys)) = n)) (PreH13 : (increasing xs)) (PreH14 : (increasing ys)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH17 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH18 : ((Z.rem (m + n) 2) <= 1)) (PreH19 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH20 : (half = (Z.quot ((m + n) + 1) 2))) (PreH21 : (1 <= half)) (PreH22 : (m <= half)) (PreH23 : (half <= n)) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= m)) (PreH26 : ((0 : Int) <= j)) (PreH27 : (j <= n)) (PreH28 : ((i + j) = half)) (PreH29 : ((0 : Int) <= lo)) (PreH30 : (lo <= hi)) (PreH31 : (hi <= m)) (PreH32 : (lo <= i)) (PreH33 : (i <= hi)) (PreH34 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def median_partition_safety_wit_33 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH2 : (i < m)) (PreH3 : (j > (0 : Int))) (PreH4 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH5 : (j < n)) (PreH6 : (i > (0 : Int))) (PreH7 : ((0 : Int) <= m)) (PreH8 : (m <= 100000)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 100000)) (PreH11 : (1 <= (m + n))) (PreH12 : (m <= n)) (PreH13 : (((@Zlength Int) (xs)) = m)) (PreH14 : (((@Zlength Int) (ys)) = n)) (PreH15 : (increasing xs)) (PreH16 : (increasing ys)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH19 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH20 : ((Z.rem (m + n) 2) <= 1)) (PreH21 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH22 : (half = (Z.quot ((m + n) + 1) 2))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= m)) (PreH28 : ((0 : Int) <= j)) (PreH29 : (j <= n)) (PreH30 : ((i + j) = half)) (PreH31 : ((0 : Int) <= lo)) (PreH32 : (lo <= hi)) (PreH33 : (hi <= m)) (PreH34 : (lo <= i)) (PreH35 : (i <= hi)) (PreH36 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def median_partition_safety_wit_34 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i >= m)) (PreH3 : (j > (0 : Int))) (PreH4 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH5 : (j < n)) (PreH6 : (i > (0 : Int))) (PreH7 : ((0 : Int) <= m)) (PreH8 : (m <= 100000)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 100000)) (PreH11 : (1 <= (m + n))) (PreH12 : (m <= n)) (PreH13 : (((@Zlength Int) (xs)) = m)) (PreH14 : (((@Zlength Int) (ys)) = n)) (PreH15 : (increasing xs)) (PreH16 : (increasing ys)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH19 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH20 : ((Z.rem (m + n) 2) <= 1)) (PreH21 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH22 : (half = (Z.quot ((m + n) + 1) 2))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= m)) (PreH28 : ((0 : Int) <= j)) (PreH29 : (j <= n)) (PreH30 : ((i + j) = half)) (PreH31 : ((0 : Int) <= lo)) (PreH32 : (lo <= hi)) (PreH33 : (hi <= m)) (PreH34 : (lo <= i)) (PreH35 : (i <= hi)) (PreH36 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ False ”

noncomputable def median_partition_safety_wit_35 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i ≠ (0 : Int))) (PreH2 : (i >= m)) (PreH3 : (j > (0 : Int))) (PreH4 : (i <= (0 : Int))) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= (m + n))) (PreH10 : (m <= n)) (PreH11 : (((@Zlength Int) (xs)) = m)) (PreH12 : (((@Zlength Int) (ys)) = n)) (PreH13 : (increasing xs)) (PreH14 : (increasing ys)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH17 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH18 : ((Z.rem (m + n) 2) <= 1)) (PreH19 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH20 : (half = (Z.quot ((m + n) + 1) 2))) (PreH21 : (1 <= half)) (PreH22 : (m <= half)) (PreH23 : (half <= n)) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= m)) (PreH26 : ((0 : Int) <= j)) (PreH27 : (j <= n)) (PreH28 : ((i + j) = half)) (PreH29 : ((0 : Int) <= lo)) (PreH30 : (lo <= hi)) (PreH31 : (hi <= m)) (PreH32 : (lo <= i)) (PreH33 : (i <= hi)) (PreH34 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ False ”

noncomputable def median_partition_safety_wit_36 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (j <= (0 : Int))) (PreH3 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH4 : (j < n)) (PreH5 : (i > (0 : Int))) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 100000)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100000)) (PreH10 : (1 <= (m + n))) (PreH11 : (m <= n)) (PreH12 : (((@Zlength Int) (xs)) = m)) (PreH13 : (((@Zlength Int) (ys)) = n)) (PreH14 : (increasing xs)) (PreH15 : (increasing ys)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH18 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH19 : ((Z.rem (m + n) 2) <= 1)) (PreH20 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH21 : (half = (Z.quot ((m + n) + 1) 2))) (PreH22 : (1 <= half)) (PreH23 : (m <= half)) (PreH24 : (half <= n)) (PreH25 : ((0 : Int) <= i)) (PreH26 : (i <= m)) (PreH27 : ((0 : Int) <= j)) (PreH28 : (j <= n)) (PreH29 : ((i + j) = half)) (PreH30 : ((0 : Int) <= lo)) (PreH31 : (lo <= hi)) (PreH32 : (hi <= m)) (PreH33 : (lo <= i)) (PreH34 : (i <= hi)) (PreH35 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ False ”

noncomputable def median_partition_safety_wit_37 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i ≠ (0 : Int))) (PreH2 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH3 : (i < m)) (PreH4 : (j > (0 : Int))) (PreH5 : (i <= (0 : Int))) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 100000)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100000)) (PreH10 : (1 <= (m + n))) (PreH11 : (m <= n)) (PreH12 : (((@Zlength Int) (xs)) = m)) (PreH13 : (((@Zlength Int) (ys)) = n)) (PreH14 : (increasing xs)) (PreH15 : (increasing ys)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH18 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH19 : ((Z.rem (m + n) 2) <= 1)) (PreH20 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH21 : (half = (Z.quot ((m + n) + 1) 2))) (PreH22 : (1 <= half)) (PreH23 : (m <= half)) (PreH24 : (half <= n)) (PreH25 : ((0 : Int) <= i)) (PreH26 : (i <= m)) (PreH27 : ((0 : Int) <= j)) (PreH28 : (j <= n)) (PreH29 : ((i + j) = half)) (PreH30 : ((0 : Int) <= lo)) (PreH31 : (lo <= hi)) (PreH32 : (hi <= m)) (PreH33 : (lo <= i)) (PreH34 : (i <= hi)) (PreH35 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ False ”

noncomputable def median_partition_safety_wit_38 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH3 : (i < m)) (PreH4 : (j > (0 : Int))) (PreH5 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (i > (0 : Int))) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 100000)) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= (m + n))) (PreH13 : (m <= n)) (PreH14 : (((@Zlength Int) (xs)) = m)) (PreH15 : (((@Zlength Int) (ys)) = n)) (PreH16 : (increasing xs)) (PreH17 : (increasing ys)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH20 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH21 : ((Z.rem (m + n) 2) <= 1)) (PreH22 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH23 : (half = (Z.quot ((m + n) + 1) 2))) (PreH24 : (1 <= half)) (PreH25 : (m <= half)) (PreH26 : (half <= n)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= m)) (PreH29 : ((0 : Int) <= j)) (PreH30 : (j <= n)) (PreH31 : ((i + j) = half)) (PreH32 : ((0 : Int) <= lo)) (PreH33 : (lo <= hi)) (PreH34 : (hi <= m)) (PreH35 : (lo <= i)) (PreH36 : (i <= hi)) (PreH37 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ False ”

noncomputable def median_partition_safety_wit_39 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i >= m)) (PreH3 : (j > (0 : Int))) (PreH4 : (i <= (0 : Int))) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= (m + n))) (PreH10 : (m <= n)) (PreH11 : (((@Zlength Int) (xs)) = m)) (PreH12 : (((@Zlength Int) (ys)) = n)) (PreH13 : (increasing xs)) (PreH14 : (increasing ys)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH17 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH18 : ((Z.rem (m + n) 2) <= 1)) (PreH19 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH20 : (half = (Z.quot ((m + n) + 1) 2))) (PreH21 : (1 <= half)) (PreH22 : (m <= half)) (PreH23 : (half <= n)) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= m)) (PreH26 : ((0 : Int) <= j)) (PreH27 : (j <= n)) (PreH28 : ((i + j) = half)) (PreH29 : ((0 : Int) <= lo)) (PreH30 : (lo <= hi)) (PreH31 : (hi <= m)) (PreH32 : (lo <= i)) (PreH33 : (i <= hi)) (PreH34 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def median_partition_safety_wit_40 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i >= m)) (PreH3 : (j > (0 : Int))) (PreH4 : (i <= (0 : Int))) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= (m + n))) (PreH10 : (m <= n)) (PreH11 : (((@Zlength Int) (xs)) = m)) (PreH12 : (((@Zlength Int) (ys)) = n)) (PreH13 : (increasing xs)) (PreH14 : (increasing ys)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH17 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH18 : ((Z.rem (m + n) 2) <= 1)) (PreH19 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH20 : (half = (Z.quot ((m + n) + 1) 2))) (PreH21 : (1 <= half)) (PreH22 : (m <= half)) (PreH23 : (half <= n)) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= m)) (PreH26 : ((0 : Int) <= j)) (PreH27 : (j <= n)) (PreH28 : ((i + j) = half)) (PreH29 : ((0 : Int) <= lo)) (PreH30 : (lo <= hi)) (PreH31 : (hi <= m)) (PreH32 : (lo <= i)) (PreH33 : (i <= hi)) (PreH34 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def median_partition_safety_wit_41 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH3 : (i < m)) (PreH4 : (j > (0 : Int))) (PreH5 : (i <= (0 : Int))) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 100000)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100000)) (PreH10 : (1 <= (m + n))) (PreH11 : (m <= n)) (PreH12 : (((@Zlength Int) (xs)) = m)) (PreH13 : (((@Zlength Int) (ys)) = n)) (PreH14 : (increasing xs)) (PreH15 : (increasing ys)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH18 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH19 : ((Z.rem (m + n) 2) <= 1)) (PreH20 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH21 : (half = (Z.quot ((m + n) + 1) 2))) (PreH22 : (1 <= half)) (PreH23 : (m <= half)) (PreH24 : (half <= n)) (PreH25 : ((0 : Int) <= i)) (PreH26 : (i <= m)) (PreH27 : ((0 : Int) <= j)) (PreH28 : (j <= n)) (PreH29 : ((i + j) = half)) (PreH30 : ((0 : Int) <= lo)) (PreH31 : (lo <= hi)) (PreH32 : (hi <= m)) (PreH33 : (lo <= i)) (PreH34 : (i <= hi)) (PreH35 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def median_partition_safety_wit_42 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH3 : (i < m)) (PreH4 : (j > (0 : Int))) (PreH5 : (i <= (0 : Int))) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 100000)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100000)) (PreH10 : (1 <= (m + n))) (PreH11 : (m <= n)) (PreH12 : (((@Zlength Int) (xs)) = m)) (PreH13 : (((@Zlength Int) (ys)) = n)) (PreH14 : (increasing xs)) (PreH15 : (increasing ys)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH18 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH19 : ((Z.rem (m + n) 2) <= 1)) (PreH20 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH21 : (half = (Z.quot ((m + n) + 1) 2))) (PreH22 : (1 <= half)) (PreH23 : (m <= half)) (PreH24 : (half <= n)) (PreH25 : ((0 : Int) <= i)) (PreH26 : (i <= m)) (PreH27 : ((0 : Int) <= j)) (PreH28 : (j <= n)) (PreH29 : ((i + j) = half)) (PreH30 : ((0 : Int) <= lo)) (PreH31 : (lo <= hi)) (PreH32 : (hi <= m)) (PreH33 : (lo <= i)) (PreH34 : (i <= hi)) (PreH35 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def median_partition_safety_wit_43 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i ≠ (0 : Int))) (PreH2 : (i >= m)) (PreH3 : (j > (0 : Int))) (PreH4 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH5 : (j < n)) (PreH6 : (i > (0 : Int))) (PreH7 : ((0 : Int) <= m)) (PreH8 : (m <= 100000)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 100000)) (PreH11 : (1 <= (m + n))) (PreH12 : (m <= n)) (PreH13 : (((@Zlength Int) (xs)) = m)) (PreH14 : (((@Zlength Int) (ys)) = n)) (PreH15 : (increasing xs)) (PreH16 : (increasing ys)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH19 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH20 : ((Z.rem (m + n) 2) <= 1)) (PreH21 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH22 : (half = (Z.quot ((m + n) + 1) 2))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= m)) (PreH28 : ((0 : Int) <= j)) (PreH29 : (j <= n)) (PreH30 : ((i + j) = half)) (PreH31 : ((0 : Int) <= lo)) (PreH32 : (lo <= hi)) (PreH33 : (hi <= m)) (PreH34 : (lo <= i)) (PreH35 : (i <= hi)) (PreH36 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def median_partition_safety_wit_44 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i ≠ (0 : Int))) (PreH2 : (j <= (0 : Int))) (PreH3 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH4 : (j < n)) (PreH5 : (i > (0 : Int))) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 100000)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100000)) (PreH10 : (1 <= (m + n))) (PreH11 : (m <= n)) (PreH12 : (((@Zlength Int) (xs)) = m)) (PreH13 : (((@Zlength Int) (ys)) = n)) (PreH14 : (increasing xs)) (PreH15 : (increasing ys)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH18 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH19 : ((Z.rem (m + n) 2) <= 1)) (PreH20 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH21 : (half = (Z.quot ((m + n) + 1) 2))) (PreH22 : (1 <= half)) (PreH23 : (m <= half)) (PreH24 : (half <= n)) (PreH25 : ((0 : Int) <= i)) (PreH26 : (i <= m)) (PreH27 : ((0 : Int) <= j)) (PreH28 : (j <= n)) (PreH29 : ((i + j) = half)) (PreH30 : ((0 : Int) <= lo)) (PreH31 : (lo <= hi)) (PreH32 : (hi <= m)) (PreH33 : (lo <= i)) (PreH34 : (i <= hi)) (PreH35 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def median_partition_safety_wit_45 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i ≠ (0 : Int))) (PreH2 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH3 : (i < m)) (PreH4 : (j > (0 : Int))) (PreH5 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (i > (0 : Int))) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 100000)) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= (m + n))) (PreH13 : (m <= n)) (PreH14 : (((@Zlength Int) (xs)) = m)) (PreH15 : (((@Zlength Int) (ys)) = n)) (PreH16 : (increasing xs)) (PreH17 : (increasing ys)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH20 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH21 : ((Z.rem (m + n) 2) <= 1)) (PreH22 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH23 : (half = (Z.quot ((m + n) + 1) 2))) (PreH24 : (1 <= half)) (PreH25 : (m <= half)) (PreH26 : (half <= n)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= m)) (PreH29 : ((0 : Int) <= j)) (PreH30 : (j <= n)) (PreH31 : ((i + j) = half)) (PreH32 : ((0 : Int) <= lo)) (PreH33 : (lo <= hi)) (PreH34 : (hi <= m)) (PreH35 : (lo <= i)) (PreH36 : (i <= hi)) (PreH37 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def median_partition_safety_wit_46 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i >= m)) (PreH4 : (j > (0 : Int))) (PreH5 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (i > (0 : Int))) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 100000)) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= (m + n))) (PreH13 : (m <= n)) (PreH14 : (((@Zlength Int) (xs)) = m)) (PreH15 : (((@Zlength Int) (ys)) = n)) (PreH16 : (increasing xs)) (PreH17 : (increasing ys)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH20 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH21 : ((Z.rem (m + n) 2) <= 1)) (PreH22 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH23 : (half = (Z.quot ((m + n) + 1) 2))) (PreH24 : (1 <= half)) (PreH25 : (m <= half)) (PreH26 : (half <= n)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= m)) (PreH29 : ((0 : Int) <= j)) (PreH30 : (j <= n)) (PreH31 : ((i + j) = half)) (PreH32 : ((0 : Int) <= lo)) (PreH33 : (lo <= hi)) (PreH34 : (hi <= m)) (PreH35 : (lo <= i)) (PreH36 : (i <= hi)) (PreH37 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ False ”

noncomputable def median_partition_safety_wit_47 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (j <= (0 : Int))) (PreH4 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH5 : (j < n)) (PreH6 : (i > (0 : Int))) (PreH7 : ((0 : Int) <= m)) (PreH8 : (m <= 100000)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 100000)) (PreH11 : (1 <= (m + n))) (PreH12 : (m <= n)) (PreH13 : (((@Zlength Int) (xs)) = m)) (PreH14 : (((@Zlength Int) (ys)) = n)) (PreH15 : (increasing xs)) (PreH16 : (increasing ys)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH19 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH20 : ((Z.rem (m + n) 2) <= 1)) (PreH21 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH22 : (half = (Z.quot ((m + n) + 1) 2))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= m)) (PreH28 : ((0 : Int) <= j)) (PreH29 : (j <= n)) (PreH30 : ((i + j) = half)) (PreH31 : ((0 : Int) <= lo)) (PreH32 : (lo <= hi)) (PreH33 : (hi <= m)) (PreH34 : (lo <= i)) (PreH35 : (i <= hi)) (PreH36 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ False ”

noncomputable def median_partition_safety_wit_48 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH4 : (i < m)) (PreH5 : (j > (0 : Int))) (PreH6 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH7 : (j < n)) (PreH8 : (i > (0 : Int))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 100000)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= (m + n))) (PreH14 : (m <= n)) (PreH15 : (((@Zlength Int) (xs)) = m)) (PreH16 : (((@Zlength Int) (ys)) = n)) (PreH17 : (increasing xs)) (PreH18 : (increasing ys)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH21 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH22 : ((Z.rem (m + n) 2) <= 1)) (PreH23 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH24 : (half = (Z.quot ((m + n) + 1) 2))) (PreH25 : (1 <= half)) (PreH26 : (m <= half)) (PreH27 : (half <= n)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= m)) (PreH30 : ((0 : Int) <= j)) (PreH31 : (j <= n)) (PreH32 : ((i + j) = half)) (PreH33 : ((0 : Int) <= lo)) (PreH34 : (lo <= hi)) (PreH35 : (hi <= m)) (PreH36 : (lo <= i)) (PreH37 : (i <= hi)) (PreH38 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ False ”

noncomputable def median_partition_safety_wit_49 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (j <= (0 : Int))) (PreH4 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH5 : (j < n)) (PreH6 : (i > (0 : Int))) (PreH7 : ((0 : Int) <= m)) (PreH8 : (m <= 100000)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 100000)) (PreH11 : (1 <= (m + n))) (PreH12 : (m <= n)) (PreH13 : (((@Zlength Int) (xs)) = m)) (PreH14 : (((@Zlength Int) (ys)) = n)) (PreH15 : (increasing xs)) (PreH16 : (increasing ys)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH19 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH20 : ((Z.rem (m + n) 2) <= 1)) (PreH21 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH22 : (half = (Z.quot ((m + n) + 1) 2))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= m)) (PreH28 : ((0 : Int) <= j)) (PreH29 : (j <= n)) (PreH30 : ((i + j) = half)) (PreH31 : ((0 : Int) <= lo)) (PreH32 : (lo <= hi)) (PreH33 : (hi <= m)) (PreH34 : (lo <= i)) (PreH35 : (i <= hi)) (PreH36 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def median_partition_safety_wit_50 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (j <= (0 : Int))) (PreH4 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH5 : (j < n)) (PreH6 : (i > (0 : Int))) (PreH7 : ((0 : Int) <= m)) (PreH8 : (m <= 100000)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 100000)) (PreH11 : (1 <= (m + n))) (PreH12 : (m <= n)) (PreH13 : (((@Zlength Int) (xs)) = m)) (PreH14 : (((@Zlength Int) (ys)) = n)) (PreH15 : (increasing xs)) (PreH16 : (increasing ys)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH19 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH20 : ((Z.rem (m + n) 2) <= 1)) (PreH21 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH22 : (half = (Z.quot ((m + n) + 1) 2))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= m)) (PreH28 : ((0 : Int) <= j)) (PreH29 : (j <= n)) (PreH30 : ((i + j) = half)) (PreH31 : ((0 : Int) <= lo)) (PreH32 : (lo <= hi)) (PreH33 : (hi <= m)) (PreH34 : (lo <= i)) (PreH35 : (i <= hi)) (PreH36 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def median_partition_safety_wit_51 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH4 : (i < m)) (PreH5 : (j > (0 : Int))) (PreH6 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH7 : (j < n)) (PreH8 : (i > (0 : Int))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 100000)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= (m + n))) (PreH14 : (m <= n)) (PreH15 : (((@Zlength Int) (xs)) = m)) (PreH16 : (((@Zlength Int) (ys)) = n)) (PreH17 : (increasing xs)) (PreH18 : (increasing ys)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH21 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH22 : ((Z.rem (m + n) 2) <= 1)) (PreH23 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH24 : (half = (Z.quot ((m + n) + 1) 2))) (PreH25 : (1 <= half)) (PreH26 : (m <= half)) (PreH27 : (half <= n)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= m)) (PreH30 : ((0 : Int) <= j)) (PreH31 : (j <= n)) (PreH32 : ((i + j) = half)) (PreH33 : ((0 : Int) <= lo)) (PreH34 : (lo <= hi)) (PreH35 : (hi <= m)) (PreH36 : (lo <= i)) (PreH37 : (i <= hi)) (PreH38 : (SearchBounds xs ys lo hi)) ,
  (intArray.full a m xs)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.full b n ys)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def median_partition_safety_wit_52 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i >= m)) (PreH4 : (j > (0 : Int))) (PreH5 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (i > (0 : Int))) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 100000)) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= (m + n))) (PreH13 : (m <= n)) (PreH14 : (((@Zlength Int) (xs)) = m)) (PreH15 : (((@Zlength Int) (ys)) = n)) (PreH16 : (increasing xs)) (PreH17 : (increasing ys)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH20 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH21 : ((Z.rem (m + n) 2) <= 1)) (PreH22 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH23 : (half = (Z.quot ((m + n) + 1) 2))) (PreH24 : (1 <= half)) (PreH25 : (m <= half)) (PreH26 : (half <= n)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= m)) (PreH29 : ((0 : Int) <= j)) (PreH30 : (j <= n)) (PreH31 : ((i + j) = half)) (PreH32 : ((0 : Int) <= lo)) (PreH33 : (lo <= hi)) (PreH34 : (hi <= m)) (PreH35 : (lo <= i)) (PreH36 : (i <= hi)) (PreH37 : (SearchBounds xs ys lo hi)) ,
  (intArray.full a m xs)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.full b n ys)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def median_partition_safety_wit_53 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH4 : (i < m)) (PreH5 : (j > (0 : Int))) (PreH6 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH7 : (j < n)) (PreH8 : (i > (0 : Int))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 100000)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= (m + n))) (PreH14 : (m <= n)) (PreH15 : (((@Zlength Int) (xs)) = m)) (PreH16 : (((@Zlength Int) (ys)) = n)) (PreH17 : (increasing xs)) (PreH18 : (increasing ys)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH21 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH22 : ((Z.rem (m + n) 2) <= 1)) (PreH23 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH24 : (half = (Z.quot ((m + n) + 1) 2))) (PreH25 : (1 <= half)) (PreH26 : (m <= half)) (PreH27 : (half <= n)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= m)) (PreH30 : ((0 : Int) <= j)) (PreH31 : (j <= n)) (PreH32 : ((i + j) = half)) (PreH33 : ((0 : Int) <= lo)) (PreH34 : (lo <= hi)) (PreH35 : (hi <= m)) (PreH36 : (lo <= i)) (PreH37 : (i <= hi)) (PreH38 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def median_partition_safety_wit_54 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i >= m)) (PreH4 : (j > (0 : Int))) (PreH5 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (i > (0 : Int))) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 100000)) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= (m + n))) (PreH13 : (m <= n)) (PreH14 : (((@Zlength Int) (xs)) = m)) (PreH15 : (((@Zlength Int) (ys)) = n)) (PreH16 : (increasing xs)) (PreH17 : (increasing ys)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH20 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH21 : ((Z.rem (m + n) 2) <= 1)) (PreH22 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH23 : (half = (Z.quot ((m + n) + 1) 2))) (PreH24 : (1 <= half)) (PreH25 : (m <= half)) (PreH26 : (half <= n)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= m)) (PreH29 : ((0 : Int) <= j)) (PreH30 : (j <= n)) (PreH31 : ((i + j) = half)) (PreH32 : ((0 : Int) <= lo)) (PreH33 : (lo <= hi)) (PreH34 : (hi <= m)) (PreH35 : (lo <= i)) (PreH36 : (i <= hi)) (PreH37 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def median_partition_safety_wit_55 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i >= m)) (PreH4 : (j > (0 : Int))) (PreH5 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (i > (0 : Int))) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 100000)) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= (m + n))) (PreH13 : (m <= n)) (PreH14 : (((@Zlength Int) (xs)) = m)) (PreH15 : (((@Zlength Int) (ys)) = n)) (PreH16 : (increasing xs)) (PreH17 : (increasing ys)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH20 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH21 : ((Z.rem (m + n) 2) <= 1)) (PreH22 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH23 : (half = (Z.quot ((m + n) + 1) 2))) (PreH24 : (1 <= half)) (PreH25 : (m <= half)) (PreH26 : (half <= n)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= m)) (PreH29 : ((0 : Int) <= j)) (PreH30 : (j <= n)) (PreH31 : ((i + j) = half)) (PreH32 : ((0 : Int) <= lo)) (PreH33 : (lo <= hi)) (PreH34 : (hi <= m)) (PreH35 : (lo <= i)) (PreH36 : (i <= hi)) (PreH37 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def median_partition_safety_wit_56 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH4 : (i < m)) (PreH5 : (j > (0 : Int))) (PreH6 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH7 : (j < n)) (PreH8 : (i > (0 : Int))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 100000)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= (m + n))) (PreH14 : (m <= n)) (PreH15 : (((@Zlength Int) (xs)) = m)) (PreH16 : (((@Zlength Int) (ys)) = n)) (PreH17 : (increasing xs)) (PreH18 : (increasing ys)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH21 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH22 : ((Z.rem (m + n) 2) <= 1)) (PreH23 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH24 : (half = (Z.quot ((m + n) + 1) 2))) (PreH25 : (1 <= half)) (PreH26 : (m <= half)) (PreH27 : (half <= n)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= m)) (PreH30 : ((0 : Int) <= j)) (PreH31 : (j <= n)) (PreH32 : ((i + j) = half)) (PreH33 : ((0 : Int) <= lo)) (PreH34 : (lo <= hi)) (PreH35 : (hi <= m)) (PreH36 : (lo <= i)) (PreH37 : (i <= hi)) (PreH38 : (SearchBounds xs ys lo hi)) ,
  ((( &( "left" ) )) # Int |->_)
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def median_partition_safety_wit_57 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i >= m)) (PreH4 : (j > (0 : Int))) (PreH5 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (i > (0 : Int))) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 100000)) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= (m + n))) (PreH13 : (m <= n)) (PreH14 : (((@Zlength Int) (xs)) = m)) (PreH15 : (((@Zlength Int) (ys)) = n)) (PreH16 : (increasing xs)) (PreH17 : (increasing ys)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH20 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH21 : ((Z.rem (m + n) 2) <= 1)) (PreH22 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH23 : (half = (Z.quot ((m + n) + 1) 2))) (PreH24 : (1 <= half)) (PreH25 : (m <= half)) (PreH26 : (half <= n)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= m)) (PreH29 : ((0 : Int) <= j)) (PreH30 : (j <= n)) (PreH31 : ((i + j) = half)) (PreH32 : ((0 : Int) <= lo)) (PreH33 : (lo <= hi)) (PreH34 : (hi <= m)) (PreH35 : (lo <= i)) (PreH36 : (i <= hi)) (PreH37 : (SearchBounds xs ys lo hi)) ,
  (intArray.full a m xs)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.full b n ys)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def median_partition_safety_wit_58 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH4 : (i < m)) (PreH5 : (j > (0 : Int))) (PreH6 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH7 : (j < n)) (PreH8 : (i > (0 : Int))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 100000)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= (m + n))) (PreH14 : (m <= n)) (PreH15 : (((@Zlength Int) (xs)) = m)) (PreH16 : (((@Zlength Int) (ys)) = n)) (PreH17 : (increasing xs)) (PreH18 : (increasing ys)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH21 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH22 : ((Z.rem (m + n) 2) <= 1)) (PreH23 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH24 : (half = (Z.quot ((m + n) + 1) 2))) (PreH25 : (1 <= half)) (PreH26 : (m <= half)) (PreH27 : (half <= n)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= m)) (PreH30 : ((0 : Int) <= j)) (PreH31 : (j <= n)) (PreH32 : ((i + j) = half)) (PreH33 : ((0 : Int) <= lo)) (PreH34 : (lo <= hi)) (PreH35 : (hi <= m)) (PreH36 : (lo <= i)) (PreH37 : (i <= hi)) (PreH38 : (SearchBounds xs ys lo hi)) ,
  (intArray.full a m xs)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.full b n ys)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def median_partition_safety_wit_59 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) > (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : (i >= m)) (PreH5 : (j > (0 : Int))) (PreH6 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH7 : (j < n)) (PreH8 : (i > (0 : Int))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 100000)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= (m + n))) (PreH14 : (m <= n)) (PreH15 : (((@Zlength Int) (xs)) = m)) (PreH16 : (((@Zlength Int) (ys)) = n)) (PreH17 : (increasing xs)) (PreH18 : (increasing ys)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH21 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH22 : ((Z.rem (m + n) 2) <= 1)) (PreH23 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH24 : (half = (Z.quot ((m + n) + 1) 2))) (PreH25 : (1 <= half)) (PreH26 : (m <= half)) (PreH27 : (half <= n)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= m)) (PreH30 : ((0 : Int) <= j)) (PreH31 : (j <= n)) (PreH32 : ((i + j) = half)) (PreH33 : ((0 : Int) <= lo)) (PreH34 : (lo <= hi)) (PreH35 : (hi <= m)) (PreH36 : (lo <= i)) (PreH37 : (i <= hi)) (PreH38 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "left" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def median_partition_safety_wit_60 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) > (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : (i >= m)) (PreH5 : (j > (0 : Int))) (PreH6 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH7 : (j < n)) (PreH8 : (i > (0 : Int))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 100000)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= (m + n))) (PreH14 : (m <= n)) (PreH15 : (((@Zlength Int) (xs)) = m)) (PreH16 : (((@Zlength Int) (ys)) = n)) (PreH17 : (increasing xs)) (PreH18 : (increasing ys)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH21 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH22 : ((Z.rem (m + n) 2) <= 1)) (PreH23 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH24 : (half = (Z.quot ((m + n) + 1) 2))) (PreH25 : (1 <= half)) (PreH26 : (m <= half)) (PreH27 : (half <= n)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= m)) (PreH30 : ((0 : Int) <= j)) (PreH31 : (j <= n)) (PreH32 : ((i + j) = half)) (PreH33 : ((0 : Int) <= lo)) (PreH34 : (lo <= hi)) (PreH35 : (hi <= m)) (PreH36 : (lo <= i)) (PreH37 : (i <= hi)) (PreH38 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "left" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def median_partition_safety_wit_61 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) > (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH5 : (i < m)) (PreH6 : (j > (0 : Int))) (PreH7 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH8 : (j < n)) (PreH9 : (i > (0 : Int))) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 100000)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= (m + n))) (PreH15 : (m <= n)) (PreH16 : (((@Zlength Int) (xs)) = m)) (PreH17 : (((@Zlength Int) (ys)) = n)) (PreH18 : (increasing xs)) (PreH19 : (increasing ys)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH22 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH23 : ((Z.rem (m + n) 2) <= 1)) (PreH24 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH25 : (half = (Z.quot ((m + n) + 1) 2))) (PreH26 : (1 <= half)) (PreH27 : (m <= half)) (PreH28 : (half <= n)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= m)) (PreH31 : ((0 : Int) <= j)) (PreH32 : (j <= n)) (PreH33 : ((i + j) = half)) (PreH34 : ((0 : Int) <= lo)) (PreH35 : (lo <= hi)) (PreH36 : (hi <= m)) (PreH37 : (lo <= i)) (PreH38 : (i <= hi)) (PreH39 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "left" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def median_partition_safety_wit_62 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) > (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH5 : (i < m)) (PreH6 : (j > (0 : Int))) (PreH7 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH8 : (j < n)) (PreH9 : (i > (0 : Int))) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 100000)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= (m + n))) (PreH15 : (m <= n)) (PreH16 : (((@Zlength Int) (xs)) = m)) (PreH17 : (((@Zlength Int) (ys)) = n)) (PreH18 : (increasing xs)) (PreH19 : (increasing ys)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH22 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH23 : ((Z.rem (m + n) 2) <= 1)) (PreH24 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH25 : (half = (Z.quot ((m + n) + 1) 2))) (PreH26 : (1 <= half)) (PreH27 : (m <= half)) (PreH28 : (half <= n)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= m)) (PreH31 : ((0 : Int) <= j)) (PreH32 : (j <= n)) (PreH33 : ((i + j) = half)) (PreH34 : ((0 : Int) <= lo)) (PreH35 : (lo <= hi)) (PreH36 : (hi <= m)) (PreH37 : (lo <= i)) (PreH38 : (i <= hi)) (PreH39 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "left" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def median_partition_safety_wit_63 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) <= (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : (i >= m)) (PreH5 : (j > (0 : Int))) (PreH6 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH7 : (j < n)) (PreH8 : (i > (0 : Int))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 100000)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= (m + n))) (PreH14 : (m <= n)) (PreH15 : (((@Zlength Int) (xs)) = m)) (PreH16 : (((@Zlength Int) (ys)) = n)) (PreH17 : (increasing xs)) (PreH18 : (increasing ys)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH21 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH22 : ((Z.rem (m + n) 2) <= 1)) (PreH23 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH24 : (half = (Z.quot ((m + n) + 1) 2))) (PreH25 : (1 <= half)) (PreH26 : (m <= half)) (PreH27 : (half <= n)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= m)) (PreH30 : ((0 : Int) <= j)) (PreH31 : (j <= n)) (PreH32 : ((i + j) = half)) (PreH33 : ((0 : Int) <= lo)) (PreH34 : (lo <= hi)) (PreH35 : (hi <= m)) (PreH36 : (lo <= i)) (PreH37 : (i <= hi)) (PreH38 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "left" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def median_partition_safety_wit_64 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) <= (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : (i >= m)) (PreH5 : (j > (0 : Int))) (PreH6 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH7 : (j < n)) (PreH8 : (i > (0 : Int))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 100000)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= (m + n))) (PreH14 : (m <= n)) (PreH15 : (((@Zlength Int) (xs)) = m)) (PreH16 : (((@Zlength Int) (ys)) = n)) (PreH17 : (increasing xs)) (PreH18 : (increasing ys)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH21 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH22 : ((Z.rem (m + n) 2) <= 1)) (PreH23 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH24 : (half = (Z.quot ((m + n) + 1) 2))) (PreH25 : (1 <= half)) (PreH26 : (m <= half)) (PreH27 : (half <= n)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= m)) (PreH30 : ((0 : Int) <= j)) (PreH31 : (j <= n)) (PreH32 : ((i + j) = half)) (PreH33 : ((0 : Int) <= lo)) (PreH34 : (lo <= hi)) (PreH35 : (hi <= m)) (PreH36 : (lo <= i)) (PreH37 : (i <= hi)) (PreH38 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "left" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def median_partition_safety_wit_65 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) <= (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH5 : (i < m)) (PreH6 : (j > (0 : Int))) (PreH7 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH8 : (j < n)) (PreH9 : (i > (0 : Int))) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 100000)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= (m + n))) (PreH15 : (m <= n)) (PreH16 : (((@Zlength Int) (xs)) = m)) (PreH17 : (((@Zlength Int) (ys)) = n)) (PreH18 : (increasing xs)) (PreH19 : (increasing ys)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH22 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH23 : ((Z.rem (m + n) 2) <= 1)) (PreH24 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH25 : (half = (Z.quot ((m + n) + 1) 2))) (PreH26 : (1 <= half)) (PreH27 : (m <= half)) (PreH28 : (half <= n)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= m)) (PreH31 : ((0 : Int) <= j)) (PreH32 : (j <= n)) (PreH33 : ((i + j) = half)) (PreH34 : ((0 : Int) <= lo)) (PreH35 : (lo <= hi)) (PreH36 : (hi <= m)) (PreH37 : (lo <= i)) (PreH38 : (i <= hi)) (PreH39 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "left" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def median_partition_safety_wit_66 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) <= (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH5 : (i < m)) (PreH6 : (j > (0 : Int))) (PreH7 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH8 : (j < n)) (PreH9 : (i > (0 : Int))) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 100000)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= (m + n))) (PreH15 : (m <= n)) (PreH16 : (((@Zlength Int) (xs)) = m)) (PreH17 : (((@Zlength Int) (ys)) = n)) (PreH18 : (increasing xs)) (PreH19 : (increasing ys)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH22 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH23 : ((Z.rem (m + n) 2) <= 1)) (PreH24 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH25 : (half = (Z.quot ((m + n) + 1) 2))) (PreH26 : (1 <= half)) (PreH27 : (m <= half)) (PreH28 : (half <= n)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= m)) (PreH31 : ((0 : Int) <= j)) (PreH32 : (j <= n)) (PreH33 : ((i + j) = half)) (PreH34 : ((0 : Int) <= lo)) (PreH35 : (lo <= hi)) (PreH36 : (hi <= m)) (PreH37 : (lo <= i)) (PreH38 : (i <= hi)) (PreH39 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
  ** ((( &( "left" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def median_partition_safety_wit_67 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (((@Zlength Int) (xs)) = m)) (PreH8 : (((@Zlength Int) (ys)) = n)) (PreH9 : (increasing xs)) (PreH10 : (increasing ys)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH13 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH14 : ((Z.rem (m + n) 2) <= 1)) (PreH15 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH16 : (half = (Z.quot ((m + n) + 1) 2))) (PreH17 : (1 <= half)) (PreH18 : (m <= half)) (PreH19 : (half <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= m)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= n)) (PreH24 : ((i + j) = half)) (PreH25 : ((0 : Int) <= lo)) (PreH26 : (lo <= hi)) (PreH27 : (hi <= m)) (PreH28 : (lo <= i)) (PreH29 : (i <= hi)) (PreH30 : (SearchBounds xs ys lo hi)) (PreH31 : (PartitionOK xs ys i j)) (PreH32 : (PartitionLeft xs ys i j left)) (PreH33 : ((-1000000) <= left)) (PreH34 : (left <= 1000000)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (((m + n) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def median_partition_safety_wit_68 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (((@Zlength Int) (xs)) = m)) (PreH8 : (((@Zlength Int) (ys)) = n)) (PreH9 : (increasing xs)) (PreH10 : (increasing ys)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH13 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH14 : ((Z.rem (m + n) 2) <= 1)) (PreH15 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH16 : (half = (Z.quot ((m + n) + 1) 2))) (PreH17 : (1 <= half)) (PreH18 : (m <= half)) (PreH19 : (half <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= m)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= n)) (PreH24 : ((i + j) = half)) (PreH25 : ((0 : Int) <= lo)) (PreH26 : (lo <= hi)) (PreH27 : (hi <= m)) (PreH28 : (lo <= i)) (PreH29 : (i <= hi)) (PreH30 : (SearchBounds xs ys lo hi)) (PreH31 : (PartitionOK xs ys i j)) (PreH32 : (PartitionLeft xs ys i j left)) (PreH33 : ((-1000000) <= left)) (PreH34 : (left <= 1000000)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((m + n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (m + n)) ”

noncomputable def median_partition_safety_wit_69 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (((@Zlength Int) (xs)) = m)) (PreH8 : (((@Zlength Int) (ys)) = n)) (PreH9 : (increasing xs)) (PreH10 : (increasing ys)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH13 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH14 : ((Z.rem (m + n) 2) <= 1)) (PreH15 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH16 : (half = (Z.quot ((m + n) + 1) 2))) (PreH17 : (1 <= half)) (PreH18 : (m <= half)) (PreH19 : (half <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= m)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= n)) (PreH24 : ((i + j) = half)) (PreH25 : ((0 : Int) <= lo)) (PreH26 : (lo <= hi)) (PreH27 : (hi <= m)) (PreH28 : (lo <= i)) (PreH29 : (i <= hi)) (PreH30 : (SearchBounds xs ys lo hi)) (PreH31 : (PartitionOK xs ys i j)) (PreH32 : (PartitionLeft xs ys i j left)) (PreH33 : ((-1000000) <= left)) (PreH34 : (left <= 1000000)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def median_partition_safety_wit_70 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (((@Zlength Int) (xs)) = m)) (PreH8 : (((@Zlength Int) (ys)) = n)) (PreH9 : (increasing xs)) (PreH10 : (increasing ys)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH13 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH14 : ((Z.rem (m + n) 2) <= 1)) (PreH15 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH16 : (half = (Z.quot ((m + n) + 1) 2))) (PreH17 : (1 <= half)) (PreH18 : (m <= half)) (PreH19 : (half <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= m)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= n)) (PreH24 : ((i + j) = half)) (PreH25 : ((0 : Int) <= lo)) (PreH26 : (lo <= hi)) (PreH27 : (hi <= m)) (PreH28 : (lo <= i)) (PreH29 : (i <= hi)) (PreH30 : (SearchBounds xs ys lo hi)) (PreH31 : (PartitionOK xs ys i j)) (PreH32 : (PartitionLeft xs ys i j left)) (PreH33 : ((-1000000) <= left)) (PreH34 : (left <= 1000000)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def median_partition_safety_wit_71 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : ((Z.rem (m + n) 2) = 1)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : (1 <= half)) (PreH19 : (m <= half)) (PreH20 : (half <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= m)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= n)) (PreH25 : ((i + j) = half)) (PreH26 : ((0 : Int) <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= m)) (PreH29 : (lo <= i)) (PreH30 : (i <= hi)) (PreH31 : (SearchBounds xs ys lo hi)) (PreH32 : (PartitionOK xs ys i j)) (PreH33 : (PartitionLeft xs ys i j left)) (PreH34 : ((-1000000) <= left)) (PreH35 : (left <= 1000000)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((2 * left) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * left)) ”

noncomputable def median_partition_safety_wit_72 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : ((Z.rem (m + n) 2) = 1)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : (1 <= half)) (PreH19 : (m <= half)) (PreH20 : (half <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= m)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= n)) (PreH25 : ((i + j) = half)) (PreH26 : ((0 : Int) <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= m)) (PreH29 : (lo <= i)) (PreH30 : (i <= hi)) (PreH31 : (SearchBounds xs ys lo hi)) (PreH32 : (PartitionOK xs ys i j)) (PreH33 : (PartitionLeft xs ys i j left)) (PreH34 : ((-1000000) <= left)) (PreH35 : (left <= 1000000)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def median_partition_safety_wit_73 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (((@Zlength Int) (xs)) = m)) (PreH8 : (((@Zlength Int) (ys)) = n)) (PreH9 : (increasing xs)) (PreH10 : (increasing ys)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH13 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH14 : ((Z.rem (m + n) 2) <= 1)) (PreH15 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH16 : (half = (Z.quot ((m + n) + 1) 2))) (PreH17 : (1 <= half)) (PreH18 : (m <= half)) (PreH19 : (half <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= m)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= n)) (PreH24 : ((i + j) = half)) (PreH25 : ((Z.rem (m + n) 2) = (0 : Int))) (PreH26 : ((0 : Int) <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= m)) (PreH29 : (lo <= i)) (PreH30 : (i <= hi)) (PreH31 : (SearchBounds xs ys lo hi)) (PreH32 : (PartitionOK xs ys i j)) (PreH33 : (PartitionLeft xs ys i j left)) (PreH34 : (PartitionRight xs ys i j right)) (PreH35 : ((-1000000) <= left)) (PreH36 : (left <= 1000000)) (PreH37 : ((-1000000) <= right)) (PreH38 : (right <= 1000000)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((left + right) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + right)) ”

noncomputable def median_partition_safety_wit_74 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo > hi)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= m)) (PreH20 : ((0 : Int) <= hi)) (PreH21 : (hi <= m)) (PreH22 : (lo <= (hi + 1))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : (SearchBounds xs ys lo hi)) (PreH27 : ((0 : Int) <= m)) (PreH28 : (m <= 100000)) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 100000)) (PreH31 : (1 <= (m + n))) (PreH32 : (m <= n)) (PreH33 : (increasing xs)) (PreH34 : (increasing ys)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def median_partition_entail_wit_1 : Prop :=
  (
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (increasing xs)) (PreH8 : (increasing ys)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * (Z.quot ((m + n) + 1) 2)) - (Z.rem (m + n) 2))) ” &&
  “ ((Z.quot ((m + n) + 1) 2) = (Z.quot ((m + n) + 1) 2)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= m) ” &&
  “ ((0 : Int) <= (m + 1)) ” &&
  “ (1 <= (Z.quot ((m + n) + 1) 2)) ” &&
  “ (m <= (Z.quot ((m + n) + 1) 2)) ” &&
  “ ((Z.quot ((m + n) + 1) 2) <= n) ” &&
  “ (SearchBounds xs ys (0 : Int) m) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ”
  &&  (intArray.full a m xs)
  ** (intArray.full b n ys)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (increasing xs)) (PreH8 : (increasing ys)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  TT && emp 
|--
  “ (SearchBounds xs ys (0 : Int) m) ” &&
  “ ((Z.quot ((m + n) + 1) 2) <= n) ” &&
  “ (m <= (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= (Z.quot ((m + n) + 1) 2)) ” &&
  “ ((m + n) = ((2 * (Z.quot ((m + n) + 1) 2)) - (Z.rem (m + n) 2))) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (((@Zlength Int) (xs)) = m) ”
  &&  emp
)

noncomputable def median_partition_entail_wit_1_split_goal_1 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (increasing xs)) (PreH8 : (increasing ys)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  (SearchBounds xs ys (0 : Int) m)

noncomputable def median_partition_entail_wit_1_split_goal_2 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (increasing xs)) (PreH8 : (increasing ys)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((Z.quot ((m + n) + 1) 2) <= n)

noncomputable def median_partition_entail_wit_1_split_goal_3 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (increasing xs)) (PreH8 : (increasing ys)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  (m <= (Z.quot ((m + n) + 1) 2))

noncomputable def median_partition_entail_wit_1_split_goal_4 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (increasing xs)) (PreH8 : (increasing ys)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  (1 <= (Z.quot ((m + n) + 1) 2))

noncomputable def median_partition_entail_wit_1_split_goal_5 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (increasing xs)) (PreH8 : (increasing ys)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((m + n) = ((2 * (Z.quot ((m + n) + 1) 2)) - (Z.rem (m + n) 2)))

noncomputable def median_partition_entail_wit_1_split_goal_6 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (increasing xs)) (PreH8 : (increasing ys)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((Z.rem (m + n) 2) <= 1)

noncomputable def median_partition_entail_wit_1_split_goal_7 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (increasing xs)) (PreH8 : (increasing ys)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((0 : Int) <= (Z.rem (m + n) 2))

noncomputable def median_partition_entail_wit_1_split_goal_8 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (increasing xs)) (PreH8 : (increasing ys)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  (((@Zlength Int) (ys)) = n)

noncomputable def median_partition_entail_wit_1_split_goal_9 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (increasing xs)) (PreH8 : (increasing ys)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  (((@Zlength Int) (xs)) = m)

noncomputable def median_partition_entail_wit_2 : Prop :=
  (
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= m)) (PreH20 : ((0 : Int) <= hi)) (PreH21 : (hi <= m)) (PreH22 : (lo <= (hi + 1))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : (SearchBounds xs ys lo hi)) (PreH27 : ((0 : Int) <= m)) (PreH28 : (m <= 100000)) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 100000)) (PreH31 : (1 <= (m + n))) (PreH32 : (m <= n)) (PreH33 : (increasing xs)) (PreH34 : (increasing ys)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= (lo + (Z.quot (hi - lo) 2))) ” &&
  “ ((lo + (Z.quot (hi - lo) 2)) <= m) ” &&
  “ ((0 : Int) <= (half - (lo + (Z.quot (hi - lo) 2)))) ” &&
  “ ((half - (lo + (Z.quot (hi - lo) 2))) <= n) ” &&
  “ (((lo + (Z.quot (hi - lo) 2)) + (half - (lo + (Z.quot (hi - lo) 2)))) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= (lo + (Z.quot (hi - lo) 2))) ” &&
  “ ((lo + (Z.quot (hi - lo) 2)) <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ”
  &&  (intArray.full a m xs)
  ** (intArray.full b n ys)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= m)) (PreH20 : ((0 : Int) <= hi)) (PreH21 : (hi <= m)) (PreH22 : (lo <= (hi + 1))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : (SearchBounds xs ys lo hi)) (PreH27 : ((0 : Int) <= m)) (PreH28 : (m <= 100000)) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 100000)) (PreH31 : (1 <= (m + n))) (PreH32 : (m <= n)) (PreH33 : (increasing xs)) (PreH34 : (increasing ys)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  TT && emp 
|--
  “ ((lo + (Z.quot (hi - lo) 2)) <= hi) ” &&
  “ (lo <= (lo + (Z.quot (hi - lo) 2))) ” &&
  “ (((lo + (Z.quot (hi - lo) 2)) + ((Z.quot ((m + n) + 1) 2) - (lo + (Z.quot (hi - lo) 2)))) = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (((Z.quot ((m + n) + 1) 2) - (lo + (Z.quot (hi - lo) 2))) <= n) ” &&
  “ ((0 : Int) <= ((Z.quot ((m + n) + 1) 2) - (lo + (Z.quot (hi - lo) 2)))) ” &&
  “ ((lo + (Z.quot (hi - lo) 2)) <= m) ” &&
  “ ((0 : Int) <= (lo + (Z.quot (hi - lo) 2))) ”
  &&  emp
)

noncomputable def median_partition_entail_wit_2_split_goal_1 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= m)) (PreH20 : ((0 : Int) <= hi)) (PreH21 : (hi <= m)) (PreH22 : (lo <= (hi + 1))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : (SearchBounds xs ys lo hi)) (PreH27 : ((0 : Int) <= m)) (PreH28 : (m <= 100000)) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 100000)) (PreH31 : (1 <= (m + n))) (PreH32 : (m <= n)) (PreH33 : (increasing xs)) (PreH34 : (increasing ys)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((lo + (Z.quot (hi - lo) 2)) <= hi)

noncomputable def median_partition_entail_wit_2_split_goal_2 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= m)) (PreH20 : ((0 : Int) <= hi)) (PreH21 : (hi <= m)) (PreH22 : (lo <= (hi + 1))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : (SearchBounds xs ys lo hi)) (PreH27 : ((0 : Int) <= m)) (PreH28 : (m <= 100000)) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 100000)) (PreH31 : (1 <= (m + n))) (PreH32 : (m <= n)) (PreH33 : (increasing xs)) (PreH34 : (increasing ys)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  (lo <= (lo + (Z.quot (hi - lo) 2)))

noncomputable def median_partition_entail_wit_2_split_goal_3 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= m)) (PreH20 : ((0 : Int) <= hi)) (PreH21 : (hi <= m)) (PreH22 : (lo <= (hi + 1))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : (SearchBounds xs ys lo hi)) (PreH27 : ((0 : Int) <= m)) (PreH28 : (m <= 100000)) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 100000)) (PreH31 : (1 <= (m + n))) (PreH32 : (m <= n)) (PreH33 : (increasing xs)) (PreH34 : (increasing ys)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  (((lo + (Z.quot (hi - lo) 2)) + ((Z.quot ((m + n) + 1) 2) - (lo + (Z.quot (hi - lo) 2)))) = (Z.quot ((m + n) + 1) 2))

noncomputable def median_partition_entail_wit_2_split_goal_4 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= m)) (PreH20 : ((0 : Int) <= hi)) (PreH21 : (hi <= m)) (PreH22 : (lo <= (hi + 1))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : (SearchBounds xs ys lo hi)) (PreH27 : ((0 : Int) <= m)) (PreH28 : (m <= 100000)) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 100000)) (PreH31 : (1 <= (m + n))) (PreH32 : (m <= n)) (PreH33 : (increasing xs)) (PreH34 : (increasing ys)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  (((Z.quot ((m + n) + 1) 2) - (lo + (Z.quot (hi - lo) 2))) <= n)

noncomputable def median_partition_entail_wit_2_split_goal_5 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= m)) (PreH20 : ((0 : Int) <= hi)) (PreH21 : (hi <= m)) (PreH22 : (lo <= (hi + 1))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : (SearchBounds xs ys lo hi)) (PreH27 : ((0 : Int) <= m)) (PreH28 : (m <= 100000)) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 100000)) (PreH31 : (1 <= (m + n))) (PreH32 : (m <= n)) (PreH33 : (increasing xs)) (PreH34 : (increasing ys)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((0 : Int) <= ((Z.quot ((m + n) + 1) 2) - (lo + (Z.quot (hi - lo) 2))))

noncomputable def median_partition_entail_wit_2_split_goal_6 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= m)) (PreH20 : ((0 : Int) <= hi)) (PreH21 : (hi <= m)) (PreH22 : (lo <= (hi + 1))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : (SearchBounds xs ys lo hi)) (PreH27 : ((0 : Int) <= m)) (PreH28 : (m <= 100000)) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 100000)) (PreH31 : (1 <= (m + n))) (PreH32 : (m <= n)) (PreH33 : (increasing xs)) (PreH34 : (increasing ys)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((lo + (Z.quot (hi - lo) 2)) <= m)

noncomputable def median_partition_entail_wit_2_split_goal_7 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= m)) (PreH20 : ((0 : Int) <= hi)) (PreH21 : (hi <= m)) (PreH22 : (lo <= (hi + 1))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : (SearchBounds xs ys lo hi)) (PreH27 : ((0 : Int) <= m)) (PreH28 : (m <= 100000)) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 100000)) (PreH31 : (1 <= (m + n))) (PreH32 : (m <= n)) (PreH33 : (increasing xs)) (PreH34 : (increasing ys)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  ((0 : Int) <= (lo + (Z.quot (hi - lo) 2)))

noncomputable def median_partition_entail_wit_3_1 : Prop :=
  (
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i >= m)) (PreH3 : (j > (0 : Int))) (PreH4 : (i <= (0 : Int))) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= (m + n))) (PreH10 : (m <= n)) (PreH11 : (((@Zlength Int) (xs)) = m)) (PreH12 : (((@Zlength Int) (ys)) = n)) (PreH13 : (increasing xs)) (PreH14 : (increasing ys)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH17 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH18 : ((Z.rem (m + n) 2) <= 1)) (PreH19 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH20 : (half = (Z.quot ((m + n) + 1) 2))) (PreH21 : (1 <= half)) (PreH22 : (m <= half)) (PreH23 : (half <= n)) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= m)) (PreH26 : ((0 : Int) <= j)) (PreH27 : (j <= n)) (PreH28 : ((i + j) = half)) (PreH29 : ((0 : Int) <= lo)) (PreH30 : (lo <= hi)) (PreH31 : (hi <= m)) (PreH32 : (lo <= i)) (PreH33 : (i <= hi)) (PreH34 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
|--
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ” &&
  “ (PartitionOK xs ys i j) ” &&
  “ (PartitionLeft xs ys i j (Znth (j - 1) ys (0 : Int))) ” &&
  “ ((-1000000) <= (Znth (j - 1) ys (0 : Int))) ” &&
  “ ((Znth (j - 1) ys (0 : Int)) <= 1000000) ”
  &&  (intArray.full a m xs)
  ** (intArray.full b n ys)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i >= m)) (PreH3 : (j > (0 : Int))) (PreH4 : (i <= (0 : Int))) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= (m + n))) (PreH10 : (m <= n)) (PreH11 : (((@Zlength Int) (xs)) = m)) (PreH12 : (((@Zlength Int) (ys)) = n)) (PreH13 : (increasing xs)) (PreH14 : (increasing ys)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH17 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH18 : ((Z.rem (m + n) 2) <= 1)) (PreH19 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH20 : (half = (Z.quot ((m + n) + 1) 2))) (PreH21 : (1 <= half)) (PreH22 : (m <= half)) (PreH23 : (half <= n)) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= m)) (PreH26 : ((0 : Int) <= j)) (PreH27 : (j <= n)) (PreH28 : ((i + j) = half)) (PreH29 : ((0 : Int) <= lo)) (PreH30 : (lo <= hi)) (PreH31 : (hi <= m)) (PreH32 : (lo <= i)) (PreH33 : (i <= hi)) (PreH34 : (SearchBounds xs ys lo hi)) ,
  TT && emp 
|--
  “ (PartitionLeft xs ys (0 : Int) j (Znth (j - 1) ys (0 : Int))) ” &&
  “ (PartitionOK xs ys (0 : Int) j) ”
  &&  emp
)

noncomputable def median_partition_entail_wit_3_1_split_goal_1 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i >= m)) (PreH3 : (j > (0 : Int))) (PreH4 : (i <= (0 : Int))) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= (m + n))) (PreH10 : (m <= n)) (PreH11 : (((@Zlength Int) (xs)) = m)) (PreH12 : (((@Zlength Int) (ys)) = n)) (PreH13 : (increasing xs)) (PreH14 : (increasing ys)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH17 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH18 : ((Z.rem (m + n) 2) <= 1)) (PreH19 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH20 : (half = (Z.quot ((m + n) + 1) 2))) (PreH21 : (1 <= half)) (PreH22 : (m <= half)) (PreH23 : (half <= n)) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= m)) (PreH26 : ((0 : Int) <= j)) (PreH27 : (j <= n)) (PreH28 : ((i + j) = half)) (PreH29 : ((0 : Int) <= lo)) (PreH30 : (lo <= hi)) (PreH31 : (hi <= m)) (PreH32 : (lo <= i)) (PreH33 : (i <= hi)) (PreH34 : (SearchBounds xs ys lo hi)) ,
  (PartitionLeft xs ys (0 : Int) j (Znth (j - 1) ys (0 : Int)))

noncomputable def median_partition_entail_wit_3_1_split_goal_2 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i >= m)) (PreH3 : (j > (0 : Int))) (PreH4 : (i <= (0 : Int))) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= (m + n))) (PreH10 : (m <= n)) (PreH11 : (((@Zlength Int) (xs)) = m)) (PreH12 : (((@Zlength Int) (ys)) = n)) (PreH13 : (increasing xs)) (PreH14 : (increasing ys)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH17 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH18 : ((Z.rem (m + n) 2) <= 1)) (PreH19 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH20 : (half = (Z.quot ((m + n) + 1) 2))) (PreH21 : (1 <= half)) (PreH22 : (m <= half)) (PreH23 : (half <= n)) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= m)) (PreH26 : ((0 : Int) <= j)) (PreH27 : (j <= n)) (PreH28 : ((i + j) = half)) (PreH29 : ((0 : Int) <= lo)) (PreH30 : (lo <= hi)) (PreH31 : (hi <= m)) (PreH32 : (lo <= i)) (PreH33 : (i <= hi)) (PreH34 : (SearchBounds xs ys lo hi)) ,
  (PartitionOK xs ys (0 : Int) j)

noncomputable def median_partition_entail_wit_3_2 : Prop :=
  (
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH3 : (i < m)) (PreH4 : (j > (0 : Int))) (PreH5 : (i <= (0 : Int))) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 100000)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100000)) (PreH10 : (1 <= (m + n))) (PreH11 : (m <= n)) (PreH12 : (((@Zlength Int) (xs)) = m)) (PreH13 : (((@Zlength Int) (ys)) = n)) (PreH14 : (increasing xs)) (PreH15 : (increasing ys)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH18 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH19 : ((Z.rem (m + n) 2) <= 1)) (PreH20 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH21 : (half = (Z.quot ((m + n) + 1) 2))) (PreH22 : (1 <= half)) (PreH23 : (m <= half)) (PreH24 : (half <= n)) (PreH25 : ((0 : Int) <= i)) (PreH26 : (i <= m)) (PreH27 : ((0 : Int) <= j)) (PreH28 : (j <= n)) (PreH29 : ((i + j) = half)) (PreH30 : ((0 : Int) <= lo)) (PreH31 : (lo <= hi)) (PreH32 : (hi <= m)) (PreH33 : (lo <= i)) (PreH34 : (i <= hi)) (PreH35 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
|--
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ” &&
  “ (PartitionOK xs ys i j) ” &&
  “ (PartitionLeft xs ys i j (Znth (j - 1) ys (0 : Int))) ” &&
  “ ((-1000000) <= (Znth (j - 1) ys (0 : Int))) ” &&
  “ ((Znth (j - 1) ys (0 : Int)) <= 1000000) ”
  &&  (intArray.full a m xs)
  ** (intArray.full b n ys)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH3 : (i < m)) (PreH4 : (j > (0 : Int))) (PreH5 : (i <= (0 : Int))) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 100000)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100000)) (PreH10 : (1 <= (m + n))) (PreH11 : (m <= n)) (PreH12 : (((@Zlength Int) (xs)) = m)) (PreH13 : (((@Zlength Int) (ys)) = n)) (PreH14 : (increasing xs)) (PreH15 : (increasing ys)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH18 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH19 : ((Z.rem (m + n) 2) <= 1)) (PreH20 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH21 : (half = (Z.quot ((m + n) + 1) 2))) (PreH22 : (1 <= half)) (PreH23 : (m <= half)) (PreH24 : (half <= n)) (PreH25 : ((0 : Int) <= i)) (PreH26 : (i <= m)) (PreH27 : ((0 : Int) <= j)) (PreH28 : (j <= n)) (PreH29 : ((i + j) = half)) (PreH30 : ((0 : Int) <= lo)) (PreH31 : (lo <= hi)) (PreH32 : (hi <= m)) (PreH33 : (lo <= i)) (PreH34 : (i <= hi)) (PreH35 : (SearchBounds xs ys lo hi)) ,
  TT && emp 
|--
  “ (PartitionLeft xs ys (0 : Int) j (Znth (j - 1) ys (0 : Int))) ” &&
  “ (PartitionOK xs ys (0 : Int) j) ”
  &&  emp
)

noncomputable def median_partition_entail_wit_3_2_split_goal_1 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH3 : (i < m)) (PreH4 : (j > (0 : Int))) (PreH5 : (i <= (0 : Int))) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 100000)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100000)) (PreH10 : (1 <= (m + n))) (PreH11 : (m <= n)) (PreH12 : (((@Zlength Int) (xs)) = m)) (PreH13 : (((@Zlength Int) (ys)) = n)) (PreH14 : (increasing xs)) (PreH15 : (increasing ys)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH18 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH19 : ((Z.rem (m + n) 2) <= 1)) (PreH20 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH21 : (half = (Z.quot ((m + n) + 1) 2))) (PreH22 : (1 <= half)) (PreH23 : (m <= half)) (PreH24 : (half <= n)) (PreH25 : ((0 : Int) <= i)) (PreH26 : (i <= m)) (PreH27 : ((0 : Int) <= j)) (PreH28 : (j <= n)) (PreH29 : ((i + j) = half)) (PreH30 : ((0 : Int) <= lo)) (PreH31 : (lo <= hi)) (PreH32 : (hi <= m)) (PreH33 : (lo <= i)) (PreH34 : (i <= hi)) (PreH35 : (SearchBounds xs ys lo hi)) ,
  (PartitionLeft xs ys (0 : Int) j (Znth (j - 1) ys (0 : Int)))

noncomputable def median_partition_entail_wit_3_2_split_goal_2 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH3 : (i < m)) (PreH4 : (j > (0 : Int))) (PreH5 : (i <= (0 : Int))) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 100000)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100000)) (PreH10 : (1 <= (m + n))) (PreH11 : (m <= n)) (PreH12 : (((@Zlength Int) (xs)) = m)) (PreH13 : (((@Zlength Int) (ys)) = n)) (PreH14 : (increasing xs)) (PreH15 : (increasing ys)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH18 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH19 : ((Z.rem (m + n) 2) <= 1)) (PreH20 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH21 : (half = (Z.quot ((m + n) + 1) 2))) (PreH22 : (1 <= half)) (PreH23 : (m <= half)) (PreH24 : (half <= n)) (PreH25 : ((0 : Int) <= i)) (PreH26 : (i <= m)) (PreH27 : ((0 : Int) <= j)) (PreH28 : (j <= n)) (PreH29 : ((i + j) = half)) (PreH30 : ((0 : Int) <= lo)) (PreH31 : (lo <= hi)) (PreH32 : (hi <= m)) (PreH33 : (lo <= i)) (PreH34 : (i <= hi)) (PreH35 : (SearchBounds xs ys lo hi)) ,
  (PartitionOK xs ys (0 : Int) j)

noncomputable def median_partition_entail_wit_3_3 : Prop :=
  (
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (j <= (0 : Int))) (PreH4 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH5 : (j < n)) (PreH6 : (i > (0 : Int))) (PreH7 : ((0 : Int) <= m)) (PreH8 : (m <= 100000)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 100000)) (PreH11 : (1 <= (m + n))) (PreH12 : (m <= n)) (PreH13 : (((@Zlength Int) (xs)) = m)) (PreH14 : (((@Zlength Int) (ys)) = n)) (PreH15 : (increasing xs)) (PreH16 : (increasing ys)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH19 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH20 : ((Z.rem (m + n) 2) <= 1)) (PreH21 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH22 : (half = (Z.quot ((m + n) + 1) 2))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= m)) (PreH28 : ((0 : Int) <= j)) (PreH29 : (j <= n)) (PreH30 : ((i + j) = half)) (PreH31 : ((0 : Int) <= lo)) (PreH32 : (lo <= hi)) (PreH33 : (hi <= m)) (PreH34 : (lo <= i)) (PreH35 : (i <= hi)) (PreH36 : (SearchBounds xs ys lo hi)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ” &&
  “ (PartitionOK xs ys i j) ” &&
  “ (PartitionLeft xs ys i j (Znth (i - 1) xs (0 : Int))) ” &&
  “ ((-1000000) <= (Znth (i - 1) xs (0 : Int))) ” &&
  “ ((Znth (i - 1) xs (0 : Int)) <= 1000000) ”
  &&  (intArray.full a m xs)
  ** (intArray.full b n ys)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (j <= (0 : Int))) (PreH4 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH5 : (j < n)) (PreH6 : (i > (0 : Int))) (PreH7 : ((0 : Int) <= m)) (PreH8 : (m <= 100000)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 100000)) (PreH11 : (1 <= (m + n))) (PreH12 : (m <= n)) (PreH13 : (((@Zlength Int) (xs)) = m)) (PreH14 : (((@Zlength Int) (ys)) = n)) (PreH15 : (increasing xs)) (PreH16 : (increasing ys)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH19 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH20 : ((Z.rem (m + n) 2) <= 1)) (PreH21 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH22 : (half = (Z.quot ((m + n) + 1) 2))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= m)) (PreH28 : ((0 : Int) <= j)) (PreH29 : (j <= n)) (PreH30 : ((i + j) = half)) (PreH31 : ((0 : Int) <= lo)) (PreH32 : (lo <= hi)) (PreH33 : (hi <= m)) (PreH34 : (lo <= i)) (PreH35 : (i <= hi)) (PreH36 : (SearchBounds xs ys lo hi)) ,
  TT && emp 
|--
  “ (PartitionLeft xs ys i (0 : Int) (Znth (i - 1) xs (0 : Int))) ” &&
  “ (PartitionOK xs ys i (0 : Int)) ”
  &&  emp
)

noncomputable def median_partition_entail_wit_3_3_split_goal_1 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (j <= (0 : Int))) (PreH4 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH5 : (j < n)) (PreH6 : (i > (0 : Int))) (PreH7 : ((0 : Int) <= m)) (PreH8 : (m <= 100000)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 100000)) (PreH11 : (1 <= (m + n))) (PreH12 : (m <= n)) (PreH13 : (((@Zlength Int) (xs)) = m)) (PreH14 : (((@Zlength Int) (ys)) = n)) (PreH15 : (increasing xs)) (PreH16 : (increasing ys)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH19 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH20 : ((Z.rem (m + n) 2) <= 1)) (PreH21 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH22 : (half = (Z.quot ((m + n) + 1) 2))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= m)) (PreH28 : ((0 : Int) <= j)) (PreH29 : (j <= n)) (PreH30 : ((i + j) = half)) (PreH31 : ((0 : Int) <= lo)) (PreH32 : (lo <= hi)) (PreH33 : (hi <= m)) (PreH34 : (lo <= i)) (PreH35 : (i <= hi)) (PreH36 : (SearchBounds xs ys lo hi)) ,
  (PartitionLeft xs ys i (0 : Int) (Znth (i - 1) xs (0 : Int)))

noncomputable def median_partition_entail_wit_3_3_split_goal_2 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (j <= (0 : Int))) (PreH4 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH5 : (j < n)) (PreH6 : (i > (0 : Int))) (PreH7 : ((0 : Int) <= m)) (PreH8 : (m <= 100000)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 100000)) (PreH11 : (1 <= (m + n))) (PreH12 : (m <= n)) (PreH13 : (((@Zlength Int) (xs)) = m)) (PreH14 : (((@Zlength Int) (ys)) = n)) (PreH15 : (increasing xs)) (PreH16 : (increasing ys)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH19 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH20 : ((Z.rem (m + n) 2) <= 1)) (PreH21 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH22 : (half = (Z.quot ((m + n) + 1) 2))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= m)) (PreH28 : ((0 : Int) <= j)) (PreH29 : (j <= n)) (PreH30 : ((i + j) = half)) (PreH31 : ((0 : Int) <= lo)) (PreH32 : (lo <= hi)) (PreH33 : (hi <= m)) (PreH34 : (lo <= i)) (PreH35 : (i <= hi)) (PreH36 : (SearchBounds xs ys lo hi)) ,
  (PartitionOK xs ys i (0 : Int))

noncomputable def median_partition_entail_wit_3_4 : Prop :=
  (
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) > (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : (i >= m)) (PreH5 : (j > (0 : Int))) (PreH6 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH7 : (j < n)) (PreH8 : (i > (0 : Int))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 100000)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= (m + n))) (PreH14 : (m <= n)) (PreH15 : (((@Zlength Int) (xs)) = m)) (PreH16 : (((@Zlength Int) (ys)) = n)) (PreH17 : (increasing xs)) (PreH18 : (increasing ys)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH21 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH22 : ((Z.rem (m + n) 2) <= 1)) (PreH23 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH24 : (half = (Z.quot ((m + n) + 1) 2))) (PreH25 : (1 <= half)) (PreH26 : (m <= half)) (PreH27 : (half <= n)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= m)) (PreH30 : ((0 : Int) <= j)) (PreH31 : (j <= n)) (PreH32 : ((i + j) = half)) (PreH33 : ((0 : Int) <= lo)) (PreH34 : (lo <= hi)) (PreH35 : (hi <= m)) (PreH36 : (lo <= i)) (PreH37 : (i <= hi)) (PreH38 : (SearchBounds xs ys lo hi)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ” &&
  “ (PartitionOK xs ys i j) ” &&
  “ (PartitionLeft xs ys i j (Znth (i - 1) xs (0 : Int))) ” &&
  “ ((-1000000) <= (Znth (i - 1) xs (0 : Int))) ” &&
  “ ((Znth (i - 1) xs (0 : Int)) <= 1000000) ”
  &&  (intArray.full a m xs)
  ** (intArray.full b n ys)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) > (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : (i >= m)) (PreH5 : (j > (0 : Int))) (PreH6 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH7 : (j < n)) (PreH8 : (i > (0 : Int))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 100000)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= (m + n))) (PreH14 : (m <= n)) (PreH15 : (((@Zlength Int) (xs)) = m)) (PreH16 : (((@Zlength Int) (ys)) = n)) (PreH17 : (increasing xs)) (PreH18 : (increasing ys)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH21 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH22 : ((Z.rem (m + n) 2) <= 1)) (PreH23 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH24 : (half = (Z.quot ((m + n) + 1) 2))) (PreH25 : (1 <= half)) (PreH26 : (m <= half)) (PreH27 : (half <= n)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= m)) (PreH30 : ((0 : Int) <= j)) (PreH31 : (j <= n)) (PreH32 : ((i + j) = half)) (PreH33 : ((0 : Int) <= lo)) (PreH34 : (lo <= hi)) (PreH35 : (hi <= m)) (PreH36 : (lo <= i)) (PreH37 : (i <= hi)) (PreH38 : (SearchBounds xs ys lo hi)) ,
  TT && emp 
|--
  “ (PartitionLeft xs ys i j (Znth (i - 1) xs (0 : Int))) ” &&
  “ (PartitionOK xs ys i j) ”
  &&  emp
)

noncomputable def median_partition_entail_wit_3_4_split_goal_1 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) > (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : (i >= m)) (PreH5 : (j > (0 : Int))) (PreH6 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH7 : (j < n)) (PreH8 : (i > (0 : Int))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 100000)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= (m + n))) (PreH14 : (m <= n)) (PreH15 : (((@Zlength Int) (xs)) = m)) (PreH16 : (((@Zlength Int) (ys)) = n)) (PreH17 : (increasing xs)) (PreH18 : (increasing ys)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH21 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH22 : ((Z.rem (m + n) 2) <= 1)) (PreH23 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH24 : (half = (Z.quot ((m + n) + 1) 2))) (PreH25 : (1 <= half)) (PreH26 : (m <= half)) (PreH27 : (half <= n)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= m)) (PreH30 : ((0 : Int) <= j)) (PreH31 : (j <= n)) (PreH32 : ((i + j) = half)) (PreH33 : ((0 : Int) <= lo)) (PreH34 : (lo <= hi)) (PreH35 : (hi <= m)) (PreH36 : (lo <= i)) (PreH37 : (i <= hi)) (PreH38 : (SearchBounds xs ys lo hi)) ,
  (PartitionLeft xs ys i j (Znth (i - 1) xs (0 : Int)))

noncomputable def median_partition_entail_wit_3_4_split_goal_2 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) > (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : (i >= m)) (PreH5 : (j > (0 : Int))) (PreH6 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH7 : (j < n)) (PreH8 : (i > (0 : Int))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 100000)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= (m + n))) (PreH14 : (m <= n)) (PreH15 : (((@Zlength Int) (xs)) = m)) (PreH16 : (((@Zlength Int) (ys)) = n)) (PreH17 : (increasing xs)) (PreH18 : (increasing ys)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH21 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH22 : ((Z.rem (m + n) 2) <= 1)) (PreH23 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH24 : (half = (Z.quot ((m + n) + 1) 2))) (PreH25 : (1 <= half)) (PreH26 : (m <= half)) (PreH27 : (half <= n)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= m)) (PreH30 : ((0 : Int) <= j)) (PreH31 : (j <= n)) (PreH32 : ((i + j) = half)) (PreH33 : ((0 : Int) <= lo)) (PreH34 : (lo <= hi)) (PreH35 : (hi <= m)) (PreH36 : (lo <= i)) (PreH37 : (i <= hi)) (PreH38 : (SearchBounds xs ys lo hi)) ,
  (PartitionOK xs ys i j)

noncomputable def median_partition_entail_wit_3_5 : Prop :=
  (
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) > (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH5 : (i < m)) (PreH6 : (j > (0 : Int))) (PreH7 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH8 : (j < n)) (PreH9 : (i > (0 : Int))) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 100000)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= (m + n))) (PreH15 : (m <= n)) (PreH16 : (((@Zlength Int) (xs)) = m)) (PreH17 : (((@Zlength Int) (ys)) = n)) (PreH18 : (increasing xs)) (PreH19 : (increasing ys)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH22 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH23 : ((Z.rem (m + n) 2) <= 1)) (PreH24 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH25 : (half = (Z.quot ((m + n) + 1) 2))) (PreH26 : (1 <= half)) (PreH27 : (m <= half)) (PreH28 : (half <= n)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= m)) (PreH31 : ((0 : Int) <= j)) (PreH32 : (j <= n)) (PreH33 : ((i + j) = half)) (PreH34 : ((0 : Int) <= lo)) (PreH35 : (lo <= hi)) (PreH36 : (hi <= m)) (PreH37 : (lo <= i)) (PreH38 : (i <= hi)) (PreH39 : (SearchBounds xs ys lo hi)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ” &&
  “ (PartitionOK xs ys i j) ” &&
  “ (PartitionLeft xs ys i j (Znth (i - 1) xs (0 : Int))) ” &&
  “ ((-1000000) <= (Znth (i - 1) xs (0 : Int))) ” &&
  “ ((Znth (i - 1) xs (0 : Int)) <= 1000000) ”
  &&  (intArray.full a m xs)
  ** (intArray.full b n ys)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) > (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH5 : (i < m)) (PreH6 : (j > (0 : Int))) (PreH7 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH8 : (j < n)) (PreH9 : (i > (0 : Int))) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 100000)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= (m + n))) (PreH15 : (m <= n)) (PreH16 : (((@Zlength Int) (xs)) = m)) (PreH17 : (((@Zlength Int) (ys)) = n)) (PreH18 : (increasing xs)) (PreH19 : (increasing ys)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH22 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH23 : ((Z.rem (m + n) 2) <= 1)) (PreH24 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH25 : (half = (Z.quot ((m + n) + 1) 2))) (PreH26 : (1 <= half)) (PreH27 : (m <= half)) (PreH28 : (half <= n)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= m)) (PreH31 : ((0 : Int) <= j)) (PreH32 : (j <= n)) (PreH33 : ((i + j) = half)) (PreH34 : ((0 : Int) <= lo)) (PreH35 : (lo <= hi)) (PreH36 : (hi <= m)) (PreH37 : (lo <= i)) (PreH38 : (i <= hi)) (PreH39 : (SearchBounds xs ys lo hi)) ,
  TT && emp 
|--
  “ (PartitionLeft xs ys i j (Znth (i - 1) xs (0 : Int))) ” &&
  “ (PartitionOK xs ys i j) ”
  &&  emp
)

noncomputable def median_partition_entail_wit_3_5_split_goal_1 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) > (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH5 : (i < m)) (PreH6 : (j > (0 : Int))) (PreH7 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH8 : (j < n)) (PreH9 : (i > (0 : Int))) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 100000)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= (m + n))) (PreH15 : (m <= n)) (PreH16 : (((@Zlength Int) (xs)) = m)) (PreH17 : (((@Zlength Int) (ys)) = n)) (PreH18 : (increasing xs)) (PreH19 : (increasing ys)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH22 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH23 : ((Z.rem (m + n) 2) <= 1)) (PreH24 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH25 : (half = (Z.quot ((m + n) + 1) 2))) (PreH26 : (1 <= half)) (PreH27 : (m <= half)) (PreH28 : (half <= n)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= m)) (PreH31 : ((0 : Int) <= j)) (PreH32 : (j <= n)) (PreH33 : ((i + j) = half)) (PreH34 : ((0 : Int) <= lo)) (PreH35 : (lo <= hi)) (PreH36 : (hi <= m)) (PreH37 : (lo <= i)) (PreH38 : (i <= hi)) (PreH39 : (SearchBounds xs ys lo hi)) ,
  (PartitionLeft xs ys i j (Znth (i - 1) xs (0 : Int)))

noncomputable def median_partition_entail_wit_3_5_split_goal_2 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) > (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH5 : (i < m)) (PreH6 : (j > (0 : Int))) (PreH7 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH8 : (j < n)) (PreH9 : (i > (0 : Int))) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 100000)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= (m + n))) (PreH15 : (m <= n)) (PreH16 : (((@Zlength Int) (xs)) = m)) (PreH17 : (((@Zlength Int) (ys)) = n)) (PreH18 : (increasing xs)) (PreH19 : (increasing ys)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH22 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH23 : ((Z.rem (m + n) 2) <= 1)) (PreH24 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH25 : (half = (Z.quot ((m + n) + 1) 2))) (PreH26 : (1 <= half)) (PreH27 : (m <= half)) (PreH28 : (half <= n)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= m)) (PreH31 : ((0 : Int) <= j)) (PreH32 : (j <= n)) (PreH33 : ((i + j) = half)) (PreH34 : ((0 : Int) <= lo)) (PreH35 : (lo <= hi)) (PreH36 : (hi <= m)) (PreH37 : (lo <= i)) (PreH38 : (i <= hi)) (PreH39 : (SearchBounds xs ys lo hi)) ,
  (PartitionOK xs ys i j)

noncomputable def median_partition_entail_wit_3_6 : Prop :=
  (
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) <= (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : (i >= m)) (PreH5 : (j > (0 : Int))) (PreH6 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH7 : (j < n)) (PreH8 : (i > (0 : Int))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 100000)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= (m + n))) (PreH14 : (m <= n)) (PreH15 : (((@Zlength Int) (xs)) = m)) (PreH16 : (((@Zlength Int) (ys)) = n)) (PreH17 : (increasing xs)) (PreH18 : (increasing ys)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH21 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH22 : ((Z.rem (m + n) 2) <= 1)) (PreH23 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH24 : (half = (Z.quot ((m + n) + 1) 2))) (PreH25 : (1 <= half)) (PreH26 : (m <= half)) (PreH27 : (half <= n)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= m)) (PreH30 : ((0 : Int) <= j)) (PreH31 : (j <= n)) (PreH32 : ((i + j) = half)) (PreH33 : ((0 : Int) <= lo)) (PreH34 : (lo <= hi)) (PreH35 : (hi <= m)) (PreH36 : (lo <= i)) (PreH37 : (i <= hi)) (PreH38 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
|--
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ” &&
  “ (PartitionOK xs ys i j) ” &&
  “ (PartitionLeft xs ys i j (Znth (j - 1) ys (0 : Int))) ” &&
  “ ((-1000000) <= (Znth (j - 1) ys (0 : Int))) ” &&
  “ ((Znth (j - 1) ys (0 : Int)) <= 1000000) ”
  &&  (intArray.full a m xs)
  ** (intArray.full b n ys)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) <= (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : (i >= m)) (PreH5 : (j > (0 : Int))) (PreH6 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH7 : (j < n)) (PreH8 : (i > (0 : Int))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 100000)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= (m + n))) (PreH14 : (m <= n)) (PreH15 : (((@Zlength Int) (xs)) = m)) (PreH16 : (((@Zlength Int) (ys)) = n)) (PreH17 : (increasing xs)) (PreH18 : (increasing ys)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH21 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH22 : ((Z.rem (m + n) 2) <= 1)) (PreH23 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH24 : (half = (Z.quot ((m + n) + 1) 2))) (PreH25 : (1 <= half)) (PreH26 : (m <= half)) (PreH27 : (half <= n)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= m)) (PreH30 : ((0 : Int) <= j)) (PreH31 : (j <= n)) (PreH32 : ((i + j) = half)) (PreH33 : ((0 : Int) <= lo)) (PreH34 : (lo <= hi)) (PreH35 : (hi <= m)) (PreH36 : (lo <= i)) (PreH37 : (i <= hi)) (PreH38 : (SearchBounds xs ys lo hi)) ,
  TT && emp 
|--
  “ (PartitionLeft xs ys i j (Znth (j - 1) ys (0 : Int))) ” &&
  “ (PartitionOK xs ys i j) ”
  &&  emp
)

noncomputable def median_partition_entail_wit_3_6_split_goal_1 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) <= (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : (i >= m)) (PreH5 : (j > (0 : Int))) (PreH6 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH7 : (j < n)) (PreH8 : (i > (0 : Int))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 100000)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= (m + n))) (PreH14 : (m <= n)) (PreH15 : (((@Zlength Int) (xs)) = m)) (PreH16 : (((@Zlength Int) (ys)) = n)) (PreH17 : (increasing xs)) (PreH18 : (increasing ys)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH21 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH22 : ((Z.rem (m + n) 2) <= 1)) (PreH23 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH24 : (half = (Z.quot ((m + n) + 1) 2))) (PreH25 : (1 <= half)) (PreH26 : (m <= half)) (PreH27 : (half <= n)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= m)) (PreH30 : ((0 : Int) <= j)) (PreH31 : (j <= n)) (PreH32 : ((i + j) = half)) (PreH33 : ((0 : Int) <= lo)) (PreH34 : (lo <= hi)) (PreH35 : (hi <= m)) (PreH36 : (lo <= i)) (PreH37 : (i <= hi)) (PreH38 : (SearchBounds xs ys lo hi)) ,
  (PartitionLeft xs ys i j (Znth (j - 1) ys (0 : Int)))

noncomputable def median_partition_entail_wit_3_6_split_goal_2 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) <= (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : (i >= m)) (PreH5 : (j > (0 : Int))) (PreH6 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH7 : (j < n)) (PreH8 : (i > (0 : Int))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 100000)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= (m + n))) (PreH14 : (m <= n)) (PreH15 : (((@Zlength Int) (xs)) = m)) (PreH16 : (((@Zlength Int) (ys)) = n)) (PreH17 : (increasing xs)) (PreH18 : (increasing ys)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH21 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH22 : ((Z.rem (m + n) 2) <= 1)) (PreH23 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH24 : (half = (Z.quot ((m + n) + 1) 2))) (PreH25 : (1 <= half)) (PreH26 : (m <= half)) (PreH27 : (half <= n)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= m)) (PreH30 : ((0 : Int) <= j)) (PreH31 : (j <= n)) (PreH32 : ((i + j) = half)) (PreH33 : ((0 : Int) <= lo)) (PreH34 : (lo <= hi)) (PreH35 : (hi <= m)) (PreH36 : (lo <= i)) (PreH37 : (i <= hi)) (PreH38 : (SearchBounds xs ys lo hi)) ,
  (PartitionOK xs ys i j)

noncomputable def median_partition_entail_wit_3_7 : Prop :=
  (
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) <= (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH5 : (i < m)) (PreH6 : (j > (0 : Int))) (PreH7 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH8 : (j < n)) (PreH9 : (i > (0 : Int))) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 100000)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= (m + n))) (PreH15 : (m <= n)) (PreH16 : (((@Zlength Int) (xs)) = m)) (PreH17 : (((@Zlength Int) (ys)) = n)) (PreH18 : (increasing xs)) (PreH19 : (increasing ys)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH22 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH23 : ((Z.rem (m + n) 2) <= 1)) (PreH24 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH25 : (half = (Z.quot ((m + n) + 1) 2))) (PreH26 : (1 <= half)) (PreH27 : (m <= half)) (PreH28 : (half <= n)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= m)) (PreH31 : ((0 : Int) <= j)) (PreH32 : (j <= n)) (PreH33 : ((i + j) = half)) (PreH34 : ((0 : Int) <= lo)) (PreH35 : (lo <= hi)) (PreH36 : (hi <= m)) (PreH37 : (lo <= i)) (PreH38 : (i <= hi)) (PreH39 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
|--
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ” &&
  “ (PartitionOK xs ys i j) ” &&
  “ (PartitionLeft xs ys i j (Znth (j - 1) ys (0 : Int))) ” &&
  “ ((-1000000) <= (Znth (j - 1) ys (0 : Int))) ” &&
  “ ((Znth (j - 1) ys (0 : Int)) <= 1000000) ”
  &&  (intArray.full a m xs)
  ** (intArray.full b n ys)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) <= (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH5 : (i < m)) (PreH6 : (j > (0 : Int))) (PreH7 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH8 : (j < n)) (PreH9 : (i > (0 : Int))) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 100000)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= (m + n))) (PreH15 : (m <= n)) (PreH16 : (((@Zlength Int) (xs)) = m)) (PreH17 : (((@Zlength Int) (ys)) = n)) (PreH18 : (increasing xs)) (PreH19 : (increasing ys)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH22 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH23 : ((Z.rem (m + n) 2) <= 1)) (PreH24 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH25 : (half = (Z.quot ((m + n) + 1) 2))) (PreH26 : (1 <= half)) (PreH27 : (m <= half)) (PreH28 : (half <= n)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= m)) (PreH31 : ((0 : Int) <= j)) (PreH32 : (j <= n)) (PreH33 : ((i + j) = half)) (PreH34 : ((0 : Int) <= lo)) (PreH35 : (lo <= hi)) (PreH36 : (hi <= m)) (PreH37 : (lo <= i)) (PreH38 : (i <= hi)) (PreH39 : (SearchBounds xs ys lo hi)) ,
  TT && emp 
|--
  “ (PartitionLeft xs ys i j (Znth (j - 1) ys (0 : Int))) ” &&
  “ (PartitionOK xs ys i j) ”
  &&  emp
)

noncomputable def median_partition_entail_wit_3_7_split_goal_1 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) <= (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH5 : (i < m)) (PreH6 : (j > (0 : Int))) (PreH7 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH8 : (j < n)) (PreH9 : (i > (0 : Int))) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 100000)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= (m + n))) (PreH15 : (m <= n)) (PreH16 : (((@Zlength Int) (xs)) = m)) (PreH17 : (((@Zlength Int) (ys)) = n)) (PreH18 : (increasing xs)) (PreH19 : (increasing ys)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH22 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH23 : ((Z.rem (m + n) 2) <= 1)) (PreH24 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH25 : (half = (Z.quot ((m + n) + 1) 2))) (PreH26 : (1 <= half)) (PreH27 : (m <= half)) (PreH28 : (half <= n)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= m)) (PreH31 : ((0 : Int) <= j)) (PreH32 : (j <= n)) (PreH33 : ((i + j) = half)) (PreH34 : ((0 : Int) <= lo)) (PreH35 : (lo <= hi)) (PreH36 : (hi <= m)) (PreH37 : (lo <= i)) (PreH38 : (i <= hi)) (PreH39 : (SearchBounds xs ys lo hi)) ,
  (PartitionLeft xs ys i j (Znth (j - 1) ys (0 : Int)))

noncomputable def median_partition_entail_wit_3_7_split_goal_2 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) <= (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH5 : (i < m)) (PreH6 : (j > (0 : Int))) (PreH7 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH8 : (j < n)) (PreH9 : (i > (0 : Int))) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 100000)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= (m + n))) (PreH15 : (m <= n)) (PreH16 : (((@Zlength Int) (xs)) = m)) (PreH17 : (((@Zlength Int) (ys)) = n)) (PreH18 : (increasing xs)) (PreH19 : (increasing ys)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH22 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH23 : ((Z.rem (m + n) 2) <= 1)) (PreH24 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH25 : (half = (Z.quot ((m + n) + 1) 2))) (PreH26 : (1 <= half)) (PreH27 : (m <= half)) (PreH28 : (half <= n)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= m)) (PreH31 : ((0 : Int) <= j)) (PreH32 : (j <= n)) (PreH33 : ((i + j) = half)) (PreH34 : ((0 : Int) <= lo)) (PreH35 : (lo <= hi)) (PreH36 : (hi <= m)) (PreH37 : (lo <= i)) (PreH38 : (i <= hi)) (PreH39 : (SearchBounds xs ys lo hi)) ,
  (PartitionOK xs ys i j)

noncomputable def median_partition_entail_wit_4 : Prop :=
  (
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : ((Z.rem (m + n) 2) ≠ 1)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : (1 <= half)) (PreH19 : (m <= half)) (PreH20 : (half <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= m)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= n)) (PreH25 : ((i + j) = half)) (PreH26 : ((0 : Int) <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= m)) (PreH29 : (lo <= i)) (PreH30 : (i <= hi)) (PreH31 : (SearchBounds xs ys lo hi)) (PreH32 : (PartitionOK xs ys i j)) (PreH33 : (PartitionLeft xs ys i j left)) (PreH34 : ((-1000000) <= left)) (PreH35 : (left <= 1000000)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ” &&
  “ (PartitionOK xs ys i j) ” &&
  “ ((Z.rem (m + n) 2) = (0 : Int)) ” &&
  “ ((i + j) < (m + n)) ” &&
  “ (PartitionLeft xs ys i j left) ” &&
  “ ((-1000000) <= left) ” &&
  “ (left <= 1000000) ”
  &&  (intArray.full a m xs)
  ** (intArray.full b n ys)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : ((Z.rem (m + n) 2) ≠ 1)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : (1 <= half)) (PreH19 : (m <= half)) (PreH20 : (half <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= m)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= n)) (PreH25 : ((i + j) = half)) (PreH26 : ((0 : Int) <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= m)) (PreH29 : (lo <= i)) (PreH30 : (i <= hi)) (PreH31 : (SearchBounds xs ys lo hi)) (PreH32 : (PartitionOK xs ys i j)) (PreH33 : (PartitionLeft xs ys i j left)) (PreH34 : ((-1000000) <= left)) (PreH35 : (left <= 1000000)) ,
  TT && emp 
|--
  “ ((i + j) < (m + n)) ” &&
  “ ((Z.rem (m + n) 2) = (0 : Int)) ”
  &&  emp
)

noncomputable def median_partition_entail_wit_4_split_goal_1 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : ((Z.rem (m + n) 2) ≠ 1)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : (1 <= half)) (PreH19 : (m <= half)) (PreH20 : (half <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= m)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= n)) (PreH25 : ((i + j) = half)) (PreH26 : ((0 : Int) <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= m)) (PreH29 : (lo <= i)) (PreH30 : (i <= hi)) (PreH31 : (SearchBounds xs ys lo hi)) (PreH32 : (PartitionOK xs ys i j)) (PreH33 : (PartitionLeft xs ys i j left)) (PreH34 : ((-1000000) <= left)) (PreH35 : (left <= 1000000)) ,
  ((i + j) < (m + n))

noncomputable def median_partition_entail_wit_4_split_goal_2 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : ((Z.rem (m + n) 2) ≠ 1)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : (1 <= half)) (PreH19 : (m <= half)) (PreH20 : (half <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= m)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= n)) (PreH25 : ((i + j) = half)) (PreH26 : ((0 : Int) <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= m)) (PreH29 : (lo <= i)) (PreH30 : (i <= hi)) (PreH31 : (SearchBounds xs ys lo hi)) (PreH32 : (PartitionOK xs ys i j)) (PreH33 : (PartitionLeft xs ys i j left)) (PreH34 : ((-1000000) <= left)) (PreH35 : (left <= 1000000)) ,
  ((Z.rem (m + n) 2) = (0 : Int))

noncomputable def median_partition_entail_wit_5_1 : Prop :=
  (
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : (i = m)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : (1 <= half)) (PreH19 : (m <= half)) (PreH20 : (half <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= m)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= n)) (PreH25 : ((i + j) = half)) (PreH26 : ((0 : Int) <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= m)) (PreH29 : (lo <= i)) (PreH30 : (i <= hi)) (PreH31 : (SearchBounds xs ys lo hi)) (PreH32 : (PartitionOK xs ys i j)) (PreH33 : ((Z.rem (m + n) 2) = (0 : Int))) (PreH34 : ((i + j) < (m + n))) (PreH35 : (PartitionLeft xs ys i j left)) (PreH36 : ((-1000000) <= left)) (PreH37 : (left <= 1000000)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
|--
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((Z.rem (m + n) 2) = (0 : Int)) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ” &&
  “ (PartitionOK xs ys i j) ” &&
  “ (PartitionLeft xs ys i j left) ” &&
  “ (PartitionRight xs ys i j (Znth j ys (0 : Int))) ” &&
  “ ((-1000000) <= left) ” &&
  “ (left <= 1000000) ” &&
  “ ((-1000000) <= (Znth j ys (0 : Int))) ” &&
  “ ((Znth j ys (0 : Int)) <= 1000000) ”
  &&  (intArray.full a m xs)
  ** (intArray.full b n ys)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : (i = m)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : (1 <= half)) (PreH19 : (m <= half)) (PreH20 : (half <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= m)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= n)) (PreH25 : ((i + j) = half)) (PreH26 : ((0 : Int) <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= m)) (PreH29 : (lo <= i)) (PreH30 : (i <= hi)) (PreH31 : (SearchBounds xs ys lo hi)) (PreH32 : (PartitionOK xs ys i j)) (PreH33 : ((Z.rem (m + n) 2) = (0 : Int))) (PreH34 : ((i + j) < (m + n))) (PreH35 : (PartitionLeft xs ys i j left)) (PreH36 : ((-1000000) <= left)) (PreH37 : (left <= 1000000)) ,
  TT && emp 
|--
  “ (PartitionRight xs ys m j (Znth j ys (0 : Int))) ”
  &&  emp
)

noncomputable def median_partition_entail_wit_5_1_split_goal_1 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : (i = m)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : (1 <= half)) (PreH19 : (m <= half)) (PreH20 : (half <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= m)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= n)) (PreH25 : ((i + j) = half)) (PreH26 : ((0 : Int) <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= m)) (PreH29 : (lo <= i)) (PreH30 : (i <= hi)) (PreH31 : (SearchBounds xs ys lo hi)) (PreH32 : (PartitionOK xs ys i j)) (PreH33 : ((Z.rem (m + n) 2) = (0 : Int))) (PreH34 : ((i + j) < (m + n))) (PreH35 : (PartitionLeft xs ys i j left)) (PreH36 : ((-1000000) <= left)) (PreH37 : (left <= 1000000)) ,
  (PartitionRight xs ys m j (Znth j ys (0 : Int)))

noncomputable def median_partition_entail_wit_5_2 : Prop :=
  (
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : (j = n)) (PreH2 : (i ≠ m)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= (m + n))) (PreH8 : (m <= n)) (PreH9 : (((@Zlength Int) (xs)) = m)) (PreH10 : (((@Zlength Int) (ys)) = n)) (PreH11 : (increasing xs)) (PreH12 : (increasing ys)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH15 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH16 : ((Z.rem (m + n) 2) <= 1)) (PreH17 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH18 : (half = (Z.quot ((m + n) + 1) 2))) (PreH19 : (1 <= half)) (PreH20 : (m <= half)) (PreH21 : (half <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= m)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= n)) (PreH26 : ((i + j) = half)) (PreH27 : ((0 : Int) <= lo)) (PreH28 : (lo <= hi)) (PreH29 : (hi <= m)) (PreH30 : (lo <= i)) (PreH31 : (i <= hi)) (PreH32 : (SearchBounds xs ys lo hi)) (PreH33 : (PartitionOK xs ys i j)) (PreH34 : ((Z.rem (m + n) 2) = (0 : Int))) (PreH35 : ((i + j) < (m + n))) (PreH36 : (PartitionLeft xs ys i j left)) (PreH37 : ((-1000000) <= left)) (PreH38 : (left <= 1000000)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((Z.rem (m + n) 2) = (0 : Int)) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ” &&
  “ (PartitionOK xs ys i j) ” &&
  “ (PartitionLeft xs ys i j left) ” &&
  “ (PartitionRight xs ys i j (Znth i xs (0 : Int))) ” &&
  “ ((-1000000) <= left) ” &&
  “ (left <= 1000000) ” &&
  “ ((-1000000) <= (Znth i xs (0 : Int))) ” &&
  “ ((Znth i xs (0 : Int)) <= 1000000) ”
  &&  (intArray.full a m xs)
  ** (intArray.full b n ys)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : (j = n)) (PreH2 : (i ≠ m)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= (m + n))) (PreH8 : (m <= n)) (PreH9 : (((@Zlength Int) (xs)) = m)) (PreH10 : (((@Zlength Int) (ys)) = n)) (PreH11 : (increasing xs)) (PreH12 : (increasing ys)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH15 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH16 : ((Z.rem (m + n) 2) <= 1)) (PreH17 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH18 : (half = (Z.quot ((m + n) + 1) 2))) (PreH19 : (1 <= half)) (PreH20 : (m <= half)) (PreH21 : (half <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= m)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= n)) (PreH26 : ((i + j) = half)) (PreH27 : ((0 : Int) <= lo)) (PreH28 : (lo <= hi)) (PreH29 : (hi <= m)) (PreH30 : (lo <= i)) (PreH31 : (i <= hi)) (PreH32 : (SearchBounds xs ys lo hi)) (PreH33 : (PartitionOK xs ys i j)) (PreH34 : ((Z.rem (m + n) 2) = (0 : Int))) (PreH35 : ((i + j) < (m + n))) (PreH36 : (PartitionLeft xs ys i j left)) (PreH37 : ((-1000000) <= left)) (PreH38 : (left <= 1000000)) ,
  TT && emp 
|--
  “ (PartitionRight xs ys i n (Znth i xs (0 : Int))) ”
  &&  emp
)

noncomputable def median_partition_entail_wit_5_2_split_goal_1 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : (j = n)) (PreH2 : (i ≠ m)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= (m + n))) (PreH8 : (m <= n)) (PreH9 : (((@Zlength Int) (xs)) = m)) (PreH10 : (((@Zlength Int) (ys)) = n)) (PreH11 : (increasing xs)) (PreH12 : (increasing ys)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH15 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH16 : ((Z.rem (m + n) 2) <= 1)) (PreH17 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH18 : (half = (Z.quot ((m + n) + 1) 2))) (PreH19 : (1 <= half)) (PreH20 : (m <= half)) (PreH21 : (half <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= m)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= n)) (PreH26 : ((i + j) = half)) (PreH27 : ((0 : Int) <= lo)) (PreH28 : (lo <= hi)) (PreH29 : (hi <= m)) (PreH30 : (lo <= i)) (PreH31 : (i <= hi)) (PreH32 : (SearchBounds xs ys lo hi)) (PreH33 : (PartitionOK xs ys i j)) (PreH34 : ((Z.rem (m + n) 2) = (0 : Int))) (PreH35 : ((i + j) < (m + n))) (PreH36 : (PartitionLeft xs ys i j left)) (PreH37 : ((-1000000) <= left)) (PreH38 : (left <= 1000000)) ,
  (PartitionRight xs ys i n (Znth i xs (0 : Int)))

noncomputable def median_partition_entail_wit_5_3 : Prop :=
  (
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : ((Znth i xs (0 : Int)) < (Znth j ys (0 : Int)))) (PreH2 : (j ≠ n)) (PreH3 : (i ≠ m)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= (m + n))) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (xs)) = m)) (PreH11 : (((@Zlength Int) (ys)) = n)) (PreH12 : (increasing xs)) (PreH13 : (increasing ys)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH16 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH17 : ((Z.rem (m + n) 2) <= 1)) (PreH18 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH19 : (half = (Z.quot ((m + n) + 1) 2))) (PreH20 : (1 <= half)) (PreH21 : (m <= half)) (PreH22 : (half <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= m)) (PreH25 : ((0 : Int) <= j)) (PreH26 : (j <= n)) (PreH27 : ((i + j) = half)) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= hi)) (PreH30 : (hi <= m)) (PreH31 : (lo <= i)) (PreH32 : (i <= hi)) (PreH33 : (SearchBounds xs ys lo hi)) (PreH34 : (PartitionOK xs ys i j)) (PreH35 : ((Z.rem (m + n) 2) = (0 : Int))) (PreH36 : ((i + j) < (m + n))) (PreH37 : (PartitionLeft xs ys i j left)) (PreH38 : ((-1000000) <= left)) (PreH39 : (left <= 1000000)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((Z.rem (m + n) 2) = (0 : Int)) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ” &&
  “ (PartitionOK xs ys i j) ” &&
  “ (PartitionLeft xs ys i j left) ” &&
  “ (PartitionRight xs ys i j (Znth i xs (0 : Int))) ” &&
  “ ((-1000000) <= left) ” &&
  “ (left <= 1000000) ” &&
  “ ((-1000000) <= (Znth i xs (0 : Int))) ” &&
  “ ((Znth i xs (0 : Int)) <= 1000000) ”
  &&  (intArray.full a m xs)
  ** (intArray.full b n ys)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : ((Znth i xs (0 : Int)) < (Znth j ys (0 : Int)))) (PreH2 : (j ≠ n)) (PreH3 : (i ≠ m)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= (m + n))) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (xs)) = m)) (PreH11 : (((@Zlength Int) (ys)) = n)) (PreH12 : (increasing xs)) (PreH13 : (increasing ys)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH16 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH17 : ((Z.rem (m + n) 2) <= 1)) (PreH18 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH19 : (half = (Z.quot ((m + n) + 1) 2))) (PreH20 : (1 <= half)) (PreH21 : (m <= half)) (PreH22 : (half <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= m)) (PreH25 : ((0 : Int) <= j)) (PreH26 : (j <= n)) (PreH27 : ((i + j) = half)) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= hi)) (PreH30 : (hi <= m)) (PreH31 : (lo <= i)) (PreH32 : (i <= hi)) (PreH33 : (SearchBounds xs ys lo hi)) (PreH34 : (PartitionOK xs ys i j)) (PreH35 : ((Z.rem (m + n) 2) = (0 : Int))) (PreH36 : ((i + j) < (m + n))) (PreH37 : (PartitionLeft xs ys i j left)) (PreH38 : ((-1000000) <= left)) (PreH39 : (left <= 1000000)) ,
  TT && emp 
|--
  “ (PartitionRight xs ys i j (Znth i xs (0 : Int))) ”
  &&  emp
)

noncomputable def median_partition_entail_wit_5_3_split_goal_1 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : ((Znth i xs (0 : Int)) < (Znth j ys (0 : Int)))) (PreH2 : (j ≠ n)) (PreH3 : (i ≠ m)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= (m + n))) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (xs)) = m)) (PreH11 : (((@Zlength Int) (ys)) = n)) (PreH12 : (increasing xs)) (PreH13 : (increasing ys)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH16 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH17 : ((Z.rem (m + n) 2) <= 1)) (PreH18 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH19 : (half = (Z.quot ((m + n) + 1) 2))) (PreH20 : (1 <= half)) (PreH21 : (m <= half)) (PreH22 : (half <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= m)) (PreH25 : ((0 : Int) <= j)) (PreH26 : (j <= n)) (PreH27 : ((i + j) = half)) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= hi)) (PreH30 : (hi <= m)) (PreH31 : (lo <= i)) (PreH32 : (i <= hi)) (PreH33 : (SearchBounds xs ys lo hi)) (PreH34 : (PartitionOK xs ys i j)) (PreH35 : ((Z.rem (m + n) 2) = (0 : Int))) (PreH36 : ((i + j) < (m + n))) (PreH37 : (PartitionLeft xs ys i j left)) (PreH38 : ((-1000000) <= left)) (PreH39 : (left <= 1000000)) ,
  (PartitionRight xs ys i j (Znth i xs (0 : Int)))

noncomputable def median_partition_entail_wit_5_4 : Prop :=
  (
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : ((Znth i xs (0 : Int)) >= (Znth j ys (0 : Int)))) (PreH2 : (j ≠ n)) (PreH3 : (i ≠ m)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= (m + n))) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (xs)) = m)) (PreH11 : (((@Zlength Int) (ys)) = n)) (PreH12 : (increasing xs)) (PreH13 : (increasing ys)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH16 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH17 : ((Z.rem (m + n) 2) <= 1)) (PreH18 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH19 : (half = (Z.quot ((m + n) + 1) 2))) (PreH20 : (1 <= half)) (PreH21 : (m <= half)) (PreH22 : (half <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= m)) (PreH25 : ((0 : Int) <= j)) (PreH26 : (j <= n)) (PreH27 : ((i + j) = half)) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= hi)) (PreH30 : (hi <= m)) (PreH31 : (lo <= i)) (PreH32 : (i <= hi)) (PreH33 : (SearchBounds xs ys lo hi)) (PreH34 : (PartitionOK xs ys i j)) (PreH35 : ((Z.rem (m + n) 2) = (0 : Int))) (PreH36 : ((i + j) < (m + n))) (PreH37 : (PartitionLeft xs ys i j left)) (PreH38 : ((-1000000) <= left)) (PreH39 : (left <= 1000000)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
|--
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((Z.rem (m + n) 2) = (0 : Int)) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ” &&
  “ (PartitionOK xs ys i j) ” &&
  “ (PartitionLeft xs ys i j left) ” &&
  “ (PartitionRight xs ys i j (Znth j ys (0 : Int))) ” &&
  “ ((-1000000) <= left) ” &&
  “ (left <= 1000000) ” &&
  “ ((-1000000) <= (Znth j ys (0 : Int))) ” &&
  “ ((Znth j ys (0 : Int)) <= 1000000) ”
  &&  (intArray.full a m xs)
  ** (intArray.full b n ys)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : ((Znth i xs (0 : Int)) >= (Znth j ys (0 : Int)))) (PreH2 : (j ≠ n)) (PreH3 : (i ≠ m)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= (m + n))) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (xs)) = m)) (PreH11 : (((@Zlength Int) (ys)) = n)) (PreH12 : (increasing xs)) (PreH13 : (increasing ys)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH16 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH17 : ((Z.rem (m + n) 2) <= 1)) (PreH18 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH19 : (half = (Z.quot ((m + n) + 1) 2))) (PreH20 : (1 <= half)) (PreH21 : (m <= half)) (PreH22 : (half <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= m)) (PreH25 : ((0 : Int) <= j)) (PreH26 : (j <= n)) (PreH27 : ((i + j) = half)) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= hi)) (PreH30 : (hi <= m)) (PreH31 : (lo <= i)) (PreH32 : (i <= hi)) (PreH33 : (SearchBounds xs ys lo hi)) (PreH34 : (PartitionOK xs ys i j)) (PreH35 : ((Z.rem (m + n) 2) = (0 : Int))) (PreH36 : ((i + j) < (m + n))) (PreH37 : (PartitionLeft xs ys i j left)) (PreH38 : ((-1000000) <= left)) (PreH39 : (left <= 1000000)) ,
  TT && emp 
|--
  “ (PartitionRight xs ys i j (Znth j ys (0 : Int))) ”
  &&  emp
)

noncomputable def median_partition_entail_wit_5_4_split_goal_1 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : ((Znth i xs (0 : Int)) >= (Znth j ys (0 : Int)))) (PreH2 : (j ≠ n)) (PreH3 : (i ≠ m)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= (m + n))) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (xs)) = m)) (PreH11 : (((@Zlength Int) (ys)) = n)) (PreH12 : (increasing xs)) (PreH13 : (increasing ys)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH16 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH17 : ((Z.rem (m + n) 2) <= 1)) (PreH18 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH19 : (half = (Z.quot ((m + n) + 1) 2))) (PreH20 : (1 <= half)) (PreH21 : (m <= half)) (PreH22 : (half <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= m)) (PreH25 : ((0 : Int) <= j)) (PreH26 : (j <= n)) (PreH27 : ((i + j) = half)) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= hi)) (PreH30 : (hi <= m)) (PreH31 : (lo <= i)) (PreH32 : (i <= hi)) (PreH33 : (SearchBounds xs ys lo hi)) (PreH34 : (PartitionOK xs ys i j)) (PreH35 : ((Z.rem (m + n) 2) = (0 : Int))) (PreH36 : ((i + j) < (m + n))) (PreH37 : (PartitionLeft xs ys i j left)) (PreH38 : ((-1000000) <= left)) (PreH39 : (left <= 1000000)) ,
  (PartitionRight xs ys i j (Znth j ys (0 : Int)))

noncomputable def median_partition_entail_wit_6_1 : Prop :=
  (
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) > (Znth j ys (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (i > (0 : Int))) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= (m + n))) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (xs)) = m)) (PreH11 : (((@Zlength Int) (ys)) = n)) (PreH12 : (increasing xs)) (PreH13 : (increasing ys)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH16 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH17 : ((Z.rem (m + n) 2) <= 1)) (PreH18 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH19 : (half = (Z.quot ((m + n) + 1) 2))) (PreH20 : (1 <= half)) (PreH21 : (m <= half)) (PreH22 : (half <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= m)) (PreH25 : ((0 : Int) <= j)) (PreH26 : (j <= n)) (PreH27 : ((i + j) = half)) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= hi)) (PreH30 : (hi <= m)) (PreH31 : (lo <= i)) (PreH32 : (i <= hi)) (PreH33 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
|--
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= m) ” &&
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) <= m) ” &&
  “ (lo <= ((i - 1) + 1)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ (SearchBounds xs ys lo (i - 1)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ”
  &&  (intArray.full a m xs)
  ** (intArray.full b n ys)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) > (Znth j ys (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (i > (0 : Int))) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= (m + n))) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (xs)) = m)) (PreH11 : (((@Zlength Int) (ys)) = n)) (PreH12 : (increasing xs)) (PreH13 : (increasing ys)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH16 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH17 : ((Z.rem (m + n) 2) <= 1)) (PreH18 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH19 : (half = (Z.quot ((m + n) + 1) 2))) (PreH20 : (1 <= half)) (PreH21 : (m <= half)) (PreH22 : (half <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= m)) (PreH25 : ((0 : Int) <= j)) (PreH26 : (j <= n)) (PreH27 : ((i + j) = half)) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= hi)) (PreH30 : (hi <= m)) (PreH31 : (lo <= i)) (PreH32 : (i <= hi)) (PreH33 : (SearchBounds xs ys lo hi)) ,
  TT && emp 
|--
  “ (lo <= ((@Zlength Int) (xs))) ” &&
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) <= ((@Zlength Int) (xs))) ” &&
  “ (lo <= ((i - 1) + 1)) ” &&
  “ (SearchBounds xs ys lo (i - 1)) ”
  &&  emp
)

noncomputable def median_partition_entail_wit_6_2 : Prop :=
  (
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (j - 1) ys (0 : Int)) > (Znth i xs (0 : Int)))) (PreH2 : (i < m)) (PreH3 : (j > (0 : Int))) (PreH4 : (i <= (0 : Int))) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= (m + n))) (PreH10 : (m <= n)) (PreH11 : (((@Zlength Int) (xs)) = m)) (PreH12 : (((@Zlength Int) (ys)) = n)) (PreH13 : (increasing xs)) (PreH14 : (increasing ys)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH17 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH18 : ((Z.rem (m + n) 2) <= 1)) (PreH19 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH20 : (half = (Z.quot ((m + n) + 1) 2))) (PreH21 : (1 <= half)) (PreH22 : (m <= half)) (PreH23 : (half <= n)) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= m)) (PreH26 : ((0 : Int) <= j)) (PreH27 : (j <= n)) (PreH28 : ((i + j) = half)) (PreH29 : ((0 : Int) <= lo)) (PreH30 : (lo <= hi)) (PreH31 : (hi <= m)) (PreH32 : (lo <= i)) (PreH33 : (i <= hi)) (PreH34 : (SearchBounds xs ys lo hi)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (hi <= m) ” &&
  “ ((i + 1) <= (hi + 1)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ (SearchBounds xs ys (i + 1) hi) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ”
  &&  (intArray.full a m xs)
  ** (intArray.full b n ys)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (j - 1) ys (0 : Int)) > (Znth i xs (0 : Int)))) (PreH2 : (i < m)) (PreH3 : (j > (0 : Int))) (PreH4 : (i <= (0 : Int))) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= (m + n))) (PreH10 : (m <= n)) (PreH11 : (((@Zlength Int) (xs)) = m)) (PreH12 : (((@Zlength Int) (ys)) = n)) (PreH13 : (increasing xs)) (PreH14 : (increasing ys)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH17 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH18 : ((Z.rem (m + n) 2) <= 1)) (PreH19 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH20 : (half = (Z.quot ((m + n) + 1) 2))) (PreH21 : (1 <= half)) (PreH22 : (m <= half)) (PreH23 : (half <= n)) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= m)) (PreH26 : ((0 : Int) <= j)) (PreH27 : (j <= n)) (PreH28 : ((i + j) = half)) (PreH29 : ((0 : Int) <= lo)) (PreH30 : (lo <= hi)) (PreH31 : (hi <= m)) (PreH32 : (lo <= i)) (PreH33 : (i <= hi)) (PreH34 : (SearchBounds xs ys lo hi)) ,
  TT && emp 
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (xs))) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ ((i + 1) <= (hi + 1)) ” &&
  “ (SearchBounds xs ys (i + 1) hi) ”
  &&  emp
)

noncomputable def median_partition_entail_wit_6_3 : Prop :=
  (
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (j - 1) ys (0 : Int)) > (Znth i xs (0 : Int)))) (PreH2 : (i < m)) (PreH3 : (j > (0 : Int))) (PreH4 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH5 : (j < n)) (PreH6 : (i > (0 : Int))) (PreH7 : ((0 : Int) <= m)) (PreH8 : (m <= 100000)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 100000)) (PreH11 : (1 <= (m + n))) (PreH12 : (m <= n)) (PreH13 : (((@Zlength Int) (xs)) = m)) (PreH14 : (((@Zlength Int) (ys)) = n)) (PreH15 : (increasing xs)) (PreH16 : (increasing ys)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH19 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH20 : ((Z.rem (m + n) 2) <= 1)) (PreH21 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH22 : (half = (Z.quot ((m + n) + 1) 2))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= m)) (PreH28 : ((0 : Int) <= j)) (PreH29 : (j <= n)) (PreH30 : ((i + j) = half)) (PreH31 : ((0 : Int) <= lo)) (PreH32 : (lo <= hi)) (PreH33 : (hi <= m)) (PreH34 : (lo <= i)) (PreH35 : (i <= hi)) (PreH36 : (SearchBounds xs ys lo hi)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (hi <= m) ” &&
  “ ((i + 1) <= (hi + 1)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ (SearchBounds xs ys (i + 1) hi) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ”
  &&  (intArray.full a m xs)
  ** (intArray.full b n ys)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (j - 1) ys (0 : Int)) > (Znth i xs (0 : Int)))) (PreH2 : (i < m)) (PreH3 : (j > (0 : Int))) (PreH4 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH5 : (j < n)) (PreH6 : (i > (0 : Int))) (PreH7 : ((0 : Int) <= m)) (PreH8 : (m <= 100000)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 100000)) (PreH11 : (1 <= (m + n))) (PreH12 : (m <= n)) (PreH13 : (((@Zlength Int) (xs)) = m)) (PreH14 : (((@Zlength Int) (ys)) = n)) (PreH15 : (increasing xs)) (PreH16 : (increasing ys)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH19 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH20 : ((Z.rem (m + n) 2) <= 1)) (PreH21 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH22 : (half = (Z.quot ((m + n) + 1) 2))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= m)) (PreH28 : ((0 : Int) <= j)) (PreH29 : (j <= n)) (PreH30 : ((i + j) = half)) (PreH31 : ((0 : Int) <= lo)) (PreH32 : (lo <= hi)) (PreH33 : (hi <= m)) (PreH34 : (lo <= i)) (PreH35 : (i <= hi)) (PreH36 : (SearchBounds xs ys lo hi)) ,
  TT && emp 
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (xs))) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ ((i + 1) <= (hi + 1)) ” &&
  “ (SearchBounds xs ys (i + 1) hi) ”
  &&  emp
)

noncomputable def median_partition_return_wit_1 : Prop :=
  (
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo > hi)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= m)) (PreH20 : ((0 : Int) <= hi)) (PreH21 : (hi <= m)) (PreH22 : (lo <= (hi + 1))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : (SearchBounds xs ys lo hi)) (PreH27 : ((0 : Int) <= m)) (PreH28 : (m <= 100000)) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 100000)) (PreH31 : (1 <= (m + n))) (PreH32 : (m <= n)) (PreH33 : (increasing xs)) (PreH34 : (increasing ys)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (MedianTwice xs ys (0 : Int)) ”
  &&  (intArray.full a m xs)
  ** (intArray.full b n ys)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo > hi)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= m)) (PreH20 : ((0 : Int) <= hi)) (PreH21 : (hi <= m)) (PreH22 : (lo <= (hi + 1))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : (SearchBounds xs ys lo hi)) (PreH27 : ((0 : Int) <= m)) (PreH28 : (m <= 100000)) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 100000)) (PreH31 : (1 <= (m + n))) (PreH32 : (m <= n)) (PreH33 : (increasing xs)) (PreH34 : (increasing ys)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  TT && emp 
|--
  “ (MedianTwice xs ys (0 : Int)) ”
  &&  emp
)

noncomputable def median_partition_return_wit_1_split_goal_1 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo > hi)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= m)) (PreH20 : ((0 : Int) <= hi)) (PreH21 : (hi <= m)) (PreH22 : (lo <= (hi + 1))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : (SearchBounds xs ys lo hi)) (PreH27 : ((0 : Int) <= m)) (PreH28 : (m <= 100000)) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 100000)) (PreH31 : (1 <= (m + n))) (PreH32 : (m <= n)) (PreH33 : (increasing xs)) (PreH34 : (increasing ys)) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  (MedianTwice xs ys (0 : Int))

noncomputable def median_partition_return_wit_2 : Prop :=
  (
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (((@Zlength Int) (xs)) = m)) (PreH8 : (((@Zlength Int) (ys)) = n)) (PreH9 : (increasing xs)) (PreH10 : (increasing ys)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH13 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH14 : ((Z.rem (m + n) 2) <= 1)) (PreH15 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH16 : (half = (Z.quot ((m + n) + 1) 2))) (PreH17 : (1 <= half)) (PreH18 : (m <= half)) (PreH19 : (half <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= m)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= n)) (PreH24 : ((i + j) = half)) (PreH25 : ((Z.rem (m + n) 2) = (0 : Int))) (PreH26 : ((0 : Int) <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= m)) (PreH29 : (lo <= i)) (PreH30 : (i <= hi)) (PreH31 : (SearchBounds xs ys lo hi)) (PreH32 : (PartitionOK xs ys i j)) (PreH33 : (PartitionLeft xs ys i j left)) (PreH34 : (PartitionRight xs ys i j right)) (PreH35 : ((-1000000) <= left)) (PreH36 : (left <= 1000000)) (PreH37 : ((-1000000) <= right)) (PreH38 : (right <= 1000000)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (MedianTwice xs ys (left + right)) ”
  &&  (intArray.full a m xs)
  ** (intArray.full b n ys)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (((@Zlength Int) (xs)) = m)) (PreH8 : (((@Zlength Int) (ys)) = n)) (PreH9 : (increasing xs)) (PreH10 : (increasing ys)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH13 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH14 : ((Z.rem (m + n) 2) <= 1)) (PreH15 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH16 : (half = (Z.quot ((m + n) + 1) 2))) (PreH17 : (1 <= half)) (PreH18 : (m <= half)) (PreH19 : (half <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= m)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= n)) (PreH24 : ((i + j) = half)) (PreH25 : ((Z.rem (m + n) 2) = (0 : Int))) (PreH26 : ((0 : Int) <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= m)) (PreH29 : (lo <= i)) (PreH30 : (i <= hi)) (PreH31 : (SearchBounds xs ys lo hi)) (PreH32 : (PartitionOK xs ys i j)) (PreH33 : (PartitionLeft xs ys i j left)) (PreH34 : (PartitionRight xs ys i j right)) (PreH35 : ((-1000000) <= left)) (PreH36 : (left <= 1000000)) (PreH37 : ((-1000000) <= right)) (PreH38 : (right <= 1000000)) ,
  TT && emp 
|--
  “ (MedianTwice xs ys (left + right)) ”
  &&  emp
)

noncomputable def median_partition_return_wit_2_split_goal_1 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((0 : Int) <= m)) (PreH2 : (m <= 100000)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= (m + n))) (PreH6 : (m <= n)) (PreH7 : (((@Zlength Int) (xs)) = m)) (PreH8 : (((@Zlength Int) (ys)) = n)) (PreH9 : (increasing xs)) (PreH10 : (increasing ys)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH13 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH14 : ((Z.rem (m + n) 2) <= 1)) (PreH15 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH16 : (half = (Z.quot ((m + n) + 1) 2))) (PreH17 : (1 <= half)) (PreH18 : (m <= half)) (PreH19 : (half <= n)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= m)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= n)) (PreH24 : ((i + j) = half)) (PreH25 : ((Z.rem (m + n) 2) = (0 : Int))) (PreH26 : ((0 : Int) <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= m)) (PreH29 : (lo <= i)) (PreH30 : (i <= hi)) (PreH31 : (SearchBounds xs ys lo hi)) (PreH32 : (PartitionOK xs ys i j)) (PreH33 : (PartitionLeft xs ys i j left)) (PreH34 : (PartitionRight xs ys i j right)) (PreH35 : ((-1000000) <= left)) (PreH36 : (left <= 1000000)) (PreH37 : ((-1000000) <= right)) (PreH38 : (right <= 1000000)) ,
  (MedianTwice xs ys (left + right))

noncomputable def median_partition_return_wit_3 : Prop :=
  (
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : ((Z.rem (m + n) 2) = 1)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : (1 <= half)) (PreH19 : (m <= half)) (PreH20 : (half <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= m)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= n)) (PreH25 : ((i + j) = half)) (PreH26 : ((0 : Int) <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= m)) (PreH29 : (lo <= i)) (PreH30 : (i <= hi)) (PreH31 : (SearchBounds xs ys lo hi)) (PreH32 : (PartitionOK xs ys i j)) (PreH33 : (PartitionLeft xs ys i j left)) (PreH34 : ((-1000000) <= left)) (PreH35 : (left <= 1000000)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (MedianTwice xs ys (2 * left)) ”
  &&  (intArray.full a m xs)
  ** (intArray.full b n ys)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : ((Z.rem (m + n) 2) = 1)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : (1 <= half)) (PreH19 : (m <= half)) (PreH20 : (half <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= m)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= n)) (PreH25 : ((i + j) = half)) (PreH26 : ((0 : Int) <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= m)) (PreH29 : (lo <= i)) (PreH30 : (i <= hi)) (PreH31 : (SearchBounds xs ys lo hi)) (PreH32 : (PartitionOK xs ys i j)) (PreH33 : (PartitionLeft xs ys i j left)) (PreH34 : ((-1000000) <= left)) (PreH35 : (left <= 1000000)) ,
  TT && emp 
|--
  “ (MedianTwice xs ys (2 * left)) ”
  &&  emp
)

noncomputable def median_partition_return_wit_3_split_goal_1 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : ((Z.rem (m + n) 2) = 1)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : (1 <= half)) (PreH19 : (m <= half)) (PreH20 : (half <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= m)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= n)) (PreH25 : ((i + j) = half)) (PreH26 : ((0 : Int) <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= m)) (PreH29 : (lo <= i)) (PreH30 : (i <= hi)) (PreH31 : (SearchBounds xs ys lo hi)) (PreH32 : (PartitionOK xs ys i j)) (PreH33 : (PartitionLeft xs ys i j left)) (PreH34 : ((-1000000) <= left)) (PreH35 : (left <= 1000000)) ,
  (MedianTwice xs ys (2 * left))

noncomputable def median_partition_partial_solve_wit_1 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j < n)) (PreH2 : (i > (0 : Int))) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= (m + n))) (PreH8 : (m <= n)) (PreH9 : (((@Zlength Int) (xs)) = m)) (PreH10 : (((@Zlength Int) (ys)) = n)) (PreH11 : (increasing xs)) (PreH12 : (increasing ys)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH15 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH16 : ((Z.rem (m + n) 2) <= 1)) (PreH17 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH18 : (half = (Z.quot ((m + n) + 1) 2))) (PreH19 : (1 <= half)) (PreH20 : (m <= half)) (PreH21 : (half <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= m)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= n)) (PreH26 : ((i + j) = half)) (PreH27 : ((0 : Int) <= lo)) (PreH28 : (lo <= hi)) (PreH29 : (hi <= m)) (PreH30 : (lo <= i)) (PreH31 : (i <= hi)) (PreH32 : (SearchBounds xs ys lo hi)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (j < n) ” &&
  “ (i > (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ”
  &&  (((a + ((i - 1) * sizeof(INT)))) # Int |-> ((Znth (i - 1) xs (0 : Int))))
  ** (intArray.missing_i a (i - 1) (0 : Int) m xs)
  ** (intArray.full b n ys)

noncomputable def median_partition_partial_solve_wit_2 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j < n)) (PreH2 : (i > (0 : Int))) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= (m + n))) (PreH8 : (m <= n)) (PreH9 : (((@Zlength Int) (xs)) = m)) (PreH10 : (((@Zlength Int) (ys)) = n)) (PreH11 : (increasing xs)) (PreH12 : (increasing ys)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH15 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH16 : ((Z.rem (m + n) 2) <= 1)) (PreH17 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH18 : (half = (Z.quot ((m + n) + 1) 2))) (PreH19 : (1 <= half)) (PreH20 : (m <= half)) (PreH21 : (half <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= m)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= n)) (PreH26 : ((i + j) = half)) (PreH27 : ((0 : Int) <= lo)) (PreH28 : (lo <= hi)) (PreH29 : (hi <= m)) (PreH30 : (lo <= i)) (PreH31 : (i <= hi)) (PreH32 : (SearchBounds xs ys lo hi)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (j < n) ” &&
  “ (i > (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ”
  &&  (((b + (j * sizeof(INT)))) # Int |-> ((Znth j ys (0 : Int))))
  ** (intArray.missing_i b j (0 : Int) n ys)
  ** (intArray.full a m xs)

noncomputable def median_partition_partial_solve_wit_3 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (j > (0 : Int))) (PreH3 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH4 : (j < n)) (PreH5 : (i > (0 : Int))) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 100000)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100000)) (PreH10 : (1 <= (m + n))) (PreH11 : (m <= n)) (PreH12 : (((@Zlength Int) (xs)) = m)) (PreH13 : (((@Zlength Int) (ys)) = n)) (PreH14 : (increasing xs)) (PreH15 : (increasing ys)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH18 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH19 : ((Z.rem (m + n) 2) <= 1)) (PreH20 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH21 : (half = (Z.quot ((m + n) + 1) 2))) (PreH22 : (1 <= half)) (PreH23 : (m <= half)) (PreH24 : (half <= n)) (PreH25 : ((0 : Int) <= i)) (PreH26 : (i <= m)) (PreH27 : ((0 : Int) <= j)) (PreH28 : (j <= n)) (PreH29 : ((i + j) = half)) (PreH30 : ((0 : Int) <= lo)) (PreH31 : (lo <= hi)) (PreH32 : (hi <= m)) (PreH33 : (lo <= i)) (PreH34 : (i <= hi)) (PreH35 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
|--
  “ (i < m) ” &&
  “ (j > (0 : Int)) ” &&
  “ ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (i > (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ”
  &&  (((b + ((j - 1) * sizeof(INT)))) # Int |-> ((Znth (j - 1) ys (0 : Int))))
  ** (intArray.missing_i b (j - 1) (0 : Int) n ys)
  ** (intArray.full a m xs)

noncomputable def median_partition_partial_solve_wit_4 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (j > (0 : Int))) (PreH3 : (i <= (0 : Int))) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= (m + n))) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (xs)) = m)) (PreH11 : (((@Zlength Int) (ys)) = n)) (PreH12 : (increasing xs)) (PreH13 : (increasing ys)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH16 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH17 : ((Z.rem (m + n) 2) <= 1)) (PreH18 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH19 : (half = (Z.quot ((m + n) + 1) 2))) (PreH20 : (1 <= half)) (PreH21 : (m <= half)) (PreH22 : (half <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= m)) (PreH25 : ((0 : Int) <= j)) (PreH26 : (j <= n)) (PreH27 : ((i + j) = half)) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= hi)) (PreH30 : (hi <= m)) (PreH31 : (lo <= i)) (PreH32 : (i <= hi)) (PreH33 : (SearchBounds xs ys lo hi)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (i < m) ” &&
  “ (j > (0 : Int)) ” &&
  “ (i <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ”
  &&  (((b + ((j - 1) * sizeof(INT)))) # Int |-> ((Znth (j - 1) ys (0 : Int))))
  ** (intArray.missing_i b (j - 1) (0 : Int) n ys)
  ** (intArray.full a m xs)

noncomputable def median_partition_partial_solve_wit_5 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (j > (0 : Int))) (PreH3 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH4 : (j < n)) (PreH5 : (i > (0 : Int))) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 100000)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100000)) (PreH10 : (1 <= (m + n))) (PreH11 : (m <= n)) (PreH12 : (((@Zlength Int) (xs)) = m)) (PreH13 : (((@Zlength Int) (ys)) = n)) (PreH14 : (increasing xs)) (PreH15 : (increasing ys)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH18 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH19 : ((Z.rem (m + n) 2) <= 1)) (PreH20 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH21 : (half = (Z.quot ((m + n) + 1) 2))) (PreH22 : (1 <= half)) (PreH23 : (m <= half)) (PreH24 : (half <= n)) (PreH25 : ((0 : Int) <= i)) (PreH26 : (i <= m)) (PreH27 : ((0 : Int) <= j)) (PreH28 : (j <= n)) (PreH29 : ((i + j) = half)) (PreH30 : ((0 : Int) <= lo)) (PreH31 : (lo <= hi)) (PreH32 : (hi <= m)) (PreH33 : (lo <= i)) (PreH34 : (i <= hi)) (PreH35 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
|--
  “ (i < m) ” &&
  “ (j > (0 : Int)) ” &&
  “ ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (i > (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i xs (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) m xs)
  ** (intArray.full b n ys)

noncomputable def median_partition_partial_solve_wit_6 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (j > (0 : Int))) (PreH3 : (i <= (0 : Int))) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= (m + n))) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (xs)) = m)) (PreH11 : (((@Zlength Int) (ys)) = n)) (PreH12 : (increasing xs)) (PreH13 : (increasing ys)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH16 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH17 : ((Z.rem (m + n) 2) <= 1)) (PreH18 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH19 : (half = (Z.quot ((m + n) + 1) 2))) (PreH20 : (1 <= half)) (PreH21 : (m <= half)) (PreH22 : (half <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= m)) (PreH25 : ((0 : Int) <= j)) (PreH26 : (j <= n)) (PreH27 : ((i + j) = half)) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= hi)) (PreH30 : (hi <= m)) (PreH31 : (lo <= i)) (PreH32 : (i <= hi)) (PreH33 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
|--
  “ (i < m) ” &&
  “ (j > (0 : Int)) ” &&
  “ (i <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i xs (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) m xs)
  ** (intArray.full b n ys)

noncomputable def median_partition_partial_solve_wit_7 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i >= m)) (PreH3 : (j > (0 : Int))) (PreH4 : (i <= (0 : Int))) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 100000)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= (m + n))) (PreH10 : (m <= n)) (PreH11 : (((@Zlength Int) (xs)) = m)) (PreH12 : (((@Zlength Int) (ys)) = n)) (PreH13 : (increasing xs)) (PreH14 : (increasing ys)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH17 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH18 : ((Z.rem (m + n) 2) <= 1)) (PreH19 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH20 : (half = (Z.quot ((m + n) + 1) 2))) (PreH21 : (1 <= half)) (PreH22 : (m <= half)) (PreH23 : (half <= n)) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= m)) (PreH26 : ((0 : Int) <= j)) (PreH27 : (j <= n)) (PreH28 : ((i + j) = half)) (PreH29 : ((0 : Int) <= lo)) (PreH30 : (lo <= hi)) (PreH31 : (hi <= m)) (PreH32 : (lo <= i)) (PreH33 : (i <= hi)) (PreH34 : (SearchBounds xs ys lo hi)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (i = (0 : Int)) ” &&
  “ (i >= m) ” &&
  “ (j > (0 : Int)) ” &&
  “ (i <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ”
  &&  (((b + ((j - 1) * sizeof(INT)))) # Int |-> ((Znth (j - 1) ys (0 : Int))))
  ** (intArray.missing_i b (j - 1) (0 : Int) n ys)
  ** (intArray.full a m xs)

noncomputable def median_partition_partial_solve_wit_8 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH3 : (i < m)) (PreH4 : (j > (0 : Int))) (PreH5 : (i <= (0 : Int))) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 100000)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100000)) (PreH10 : (1 <= (m + n))) (PreH11 : (m <= n)) (PreH12 : (((@Zlength Int) (xs)) = m)) (PreH13 : (((@Zlength Int) (ys)) = n)) (PreH14 : (increasing xs)) (PreH15 : (increasing ys)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH18 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH19 : ((Z.rem (m + n) 2) <= 1)) (PreH20 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH21 : (half = (Z.quot ((m + n) + 1) 2))) (PreH22 : (1 <= half)) (PreH23 : (m <= half)) (PreH24 : (half <= n)) (PreH25 : ((0 : Int) <= i)) (PreH26 : (i <= m)) (PreH27 : ((0 : Int) <= j)) (PreH28 : (j <= n)) (PreH29 : ((i + j) = half)) (PreH30 : ((0 : Int) <= lo)) (PreH31 : (lo <= hi)) (PreH32 : (hi <= m)) (PreH33 : (lo <= i)) (PreH34 : (i <= hi)) (PreH35 : (SearchBounds xs ys lo hi)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (i = (0 : Int)) ” &&
  “ ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int))) ” &&
  “ (i < m) ” &&
  “ (j > (0 : Int)) ” &&
  “ (i <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ”
  &&  (((b + ((j - 1) * sizeof(INT)))) # Int |-> ((Znth (j - 1) ys (0 : Int))))
  ** (intArray.missing_i b (j - 1) (0 : Int) n ys)
  ** (intArray.full a m xs)

noncomputable def median_partition_partial_solve_wit_9 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (j <= (0 : Int))) (PreH4 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH5 : (j < n)) (PreH6 : (i > (0 : Int))) (PreH7 : ((0 : Int) <= m)) (PreH8 : (m <= 100000)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 100000)) (PreH11 : (1 <= (m + n))) (PreH12 : (m <= n)) (PreH13 : (((@Zlength Int) (xs)) = m)) (PreH14 : (((@Zlength Int) (ys)) = n)) (PreH15 : (increasing xs)) (PreH16 : (increasing ys)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH19 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH20 : ((Z.rem (m + n) 2) <= 1)) (PreH21 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH22 : (half = (Z.quot ((m + n) + 1) 2))) (PreH23 : (1 <= half)) (PreH24 : (m <= half)) (PreH25 : (half <= n)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i <= m)) (PreH28 : ((0 : Int) <= j)) (PreH29 : (j <= n)) (PreH30 : ((i + j) = half)) (PreH31 : ((0 : Int) <= lo)) (PreH32 : (lo <= hi)) (PreH33 : (hi <= m)) (PreH34 : (lo <= i)) (PreH35 : (i <= hi)) (PreH36 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
|--
  “ (j = (0 : Int)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ (j <= (0 : Int)) ” &&
  “ ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (i > (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ”
  &&  (((a + ((i - 1) * sizeof(INT)))) # Int |-> ((Znth (i - 1) xs (0 : Int))))
  ** (intArray.missing_i a (i - 1) (0 : Int) m xs)
  ** (intArray.full b n ys)

noncomputable def median_partition_partial_solve_wit_10 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i >= m)) (PreH4 : (j > (0 : Int))) (PreH5 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (i > (0 : Int))) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 100000)) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= (m + n))) (PreH13 : (m <= n)) (PreH14 : (((@Zlength Int) (xs)) = m)) (PreH15 : (((@Zlength Int) (ys)) = n)) (PreH16 : (increasing xs)) (PreH17 : (increasing ys)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH20 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH21 : ((Z.rem (m + n) 2) <= 1)) (PreH22 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH23 : (half = (Z.quot ((m + n) + 1) 2))) (PreH24 : (1 <= half)) (PreH25 : (m <= half)) (PreH26 : (half <= n)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= m)) (PreH29 : ((0 : Int) <= j)) (PreH30 : (j <= n)) (PreH31 : ((i + j) = half)) (PreH32 : ((0 : Int) <= lo)) (PreH33 : (lo <= hi)) (PreH34 : (hi <= m)) (PreH35 : (lo <= i)) (PreH36 : (i <= hi)) (PreH37 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
|--
  “ (j ≠ (0 : Int)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ (i >= m) ” &&
  “ (j > (0 : Int)) ” &&
  “ ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (i > (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ”
  &&  (((a + ((i - 1) * sizeof(INT)))) # Int |-> ((Znth (i - 1) xs (0 : Int))))
  ** (intArray.missing_i a (i - 1) (0 : Int) m xs)
  ** (intArray.full b n ys)

noncomputable def median_partition_partial_solve_wit_11 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH4 : (i < m)) (PreH5 : (j > (0 : Int))) (PreH6 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH7 : (j < n)) (PreH8 : (i > (0 : Int))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 100000)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= (m + n))) (PreH14 : (m <= n)) (PreH15 : (((@Zlength Int) (xs)) = m)) (PreH16 : (((@Zlength Int) (ys)) = n)) (PreH17 : (increasing xs)) (PreH18 : (increasing ys)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH21 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH22 : ((Z.rem (m + n) 2) <= 1)) (PreH23 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH24 : (half = (Z.quot ((m + n) + 1) 2))) (PreH25 : (1 <= half)) (PreH26 : (m <= half)) (PreH27 : (half <= n)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= m)) (PreH30 : ((0 : Int) <= j)) (PreH31 : (j <= n)) (PreH32 : ((i + j) = half)) (PreH33 : ((0 : Int) <= lo)) (PreH34 : (lo <= hi)) (PreH35 : (hi <= m)) (PreH36 : (lo <= i)) (PreH37 : (i <= hi)) (PreH38 : (SearchBounds xs ys lo hi)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (j ≠ (0 : Int)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int))) ” &&
  “ (i < m) ” &&
  “ (j > (0 : Int)) ” &&
  “ ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (i > (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ”
  &&  (((a + ((i - 1) * sizeof(INT)))) # Int |-> ((Znth (i - 1) xs (0 : Int))))
  ** (intArray.missing_i a (i - 1) (0 : Int) m xs)
  ** (intArray.full b n ys)

noncomputable def median_partition_partial_solve_wit_12 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i >= m)) (PreH4 : (j > (0 : Int))) (PreH5 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH6 : (j < n)) (PreH7 : (i > (0 : Int))) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 100000)) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= (m + n))) (PreH13 : (m <= n)) (PreH14 : (((@Zlength Int) (xs)) = m)) (PreH15 : (((@Zlength Int) (ys)) = n)) (PreH16 : (increasing xs)) (PreH17 : (increasing ys)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH20 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH21 : ((Z.rem (m + n) 2) <= 1)) (PreH22 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH23 : (half = (Z.quot ((m + n) + 1) 2))) (PreH24 : (1 <= half)) (PreH25 : (m <= half)) (PreH26 : (half <= n)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= m)) (PreH29 : ((0 : Int) <= j)) (PreH30 : (j <= n)) (PreH31 : ((i + j) = half)) (PreH32 : ((0 : Int) <= lo)) (PreH33 : (lo <= hi)) (PreH34 : (hi <= m)) (PreH35 : (lo <= i)) (PreH36 : (i <= hi)) (PreH37 : (SearchBounds xs ys lo hi)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (j ≠ (0 : Int)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ (i >= m) ” &&
  “ (j > (0 : Int)) ” &&
  “ ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (i > (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ”
  &&  (((b + ((j - 1) * sizeof(INT)))) # Int |-> ((Znth (j - 1) ys (0 : Int))))
  ** (intArray.missing_i b (j - 1) (0 : Int) n ys)
  ** (intArray.full a m xs)

noncomputable def median_partition_partial_solve_wit_13 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH4 : (i < m)) (PreH5 : (j > (0 : Int))) (PreH6 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH7 : (j < n)) (PreH8 : (i > (0 : Int))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 100000)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= (m + n))) (PreH14 : (m <= n)) (PreH15 : (((@Zlength Int) (xs)) = m)) (PreH16 : (((@Zlength Int) (ys)) = n)) (PreH17 : (increasing xs)) (PreH18 : (increasing ys)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH21 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH22 : ((Z.rem (m + n) 2) <= 1)) (PreH23 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH24 : (half = (Z.quot ((m + n) + 1) 2))) (PreH25 : (1 <= half)) (PreH26 : (m <= half)) (PreH27 : (half <= n)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= m)) (PreH30 : ((0 : Int) <= j)) (PreH31 : (j <= n)) (PreH32 : ((i + j) = half)) (PreH33 : ((0 : Int) <= lo)) (PreH34 : (lo <= hi)) (PreH35 : (hi <= m)) (PreH36 : (lo <= i)) (PreH37 : (i <= hi)) (PreH38 : (SearchBounds xs ys lo hi)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (j ≠ (0 : Int)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int))) ” &&
  “ (i < m) ” &&
  “ (j > (0 : Int)) ” &&
  “ ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (i > (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ”
  &&  (((b + ((j - 1) * sizeof(INT)))) # Int |-> ((Znth (j - 1) ys (0 : Int))))
  ** (intArray.missing_i b (j - 1) (0 : Int) n ys)
  ** (intArray.full a m xs)

noncomputable def median_partition_partial_solve_wit_14 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) > (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : (i >= m)) (PreH5 : (j > (0 : Int))) (PreH6 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH7 : (j < n)) (PreH8 : (i > (0 : Int))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 100000)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= (m + n))) (PreH14 : (m <= n)) (PreH15 : (((@Zlength Int) (xs)) = m)) (PreH16 : (((@Zlength Int) (ys)) = n)) (PreH17 : (increasing xs)) (PreH18 : (increasing ys)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH21 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH22 : ((Z.rem (m + n) 2) <= 1)) (PreH23 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH24 : (half = (Z.quot ((m + n) + 1) 2))) (PreH25 : (1 <= half)) (PreH26 : (m <= half)) (PreH27 : (half <= n)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= m)) (PreH30 : ((0 : Int) <= j)) (PreH31 : (j <= n)) (PreH32 : ((i + j) = half)) (PreH33 : ((0 : Int) <= lo)) (PreH34 : (lo <= hi)) (PreH35 : (hi <= m)) (PreH36 : (lo <= i)) (PreH37 : (i <= hi)) (PreH38 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
|--
  “ ((Znth (i - 1) xs (0 : Int)) > (Znth (j - 1) ys (0 : Int))) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ (i >= m) ” &&
  “ (j > (0 : Int)) ” &&
  “ ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (i > (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ”
  &&  (((a + ((i - 1) * sizeof(INT)))) # Int |-> ((Znth (i - 1) xs (0 : Int))))
  ** (intArray.missing_i a (i - 1) (0 : Int) m xs)
  ** (intArray.full b n ys)

noncomputable def median_partition_partial_solve_wit_15 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) > (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH5 : (i < m)) (PreH6 : (j > (0 : Int))) (PreH7 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH8 : (j < n)) (PreH9 : (i > (0 : Int))) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 100000)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= (m + n))) (PreH15 : (m <= n)) (PreH16 : (((@Zlength Int) (xs)) = m)) (PreH17 : (((@Zlength Int) (ys)) = n)) (PreH18 : (increasing xs)) (PreH19 : (increasing ys)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH22 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH23 : ((Z.rem (m + n) 2) <= 1)) (PreH24 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH25 : (half = (Z.quot ((m + n) + 1) 2))) (PreH26 : (1 <= half)) (PreH27 : (m <= half)) (PreH28 : (half <= n)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= m)) (PreH31 : ((0 : Int) <= j)) (PreH32 : (j <= n)) (PreH33 : ((i + j) = half)) (PreH34 : ((0 : Int) <= lo)) (PreH35 : (lo <= hi)) (PreH36 : (hi <= m)) (PreH37 : (lo <= i)) (PreH38 : (i <= hi)) (PreH39 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
|--
  “ ((Znth (i - 1) xs (0 : Int)) > (Znth (j - 1) ys (0 : Int))) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int))) ” &&
  “ (i < m) ” &&
  “ (j > (0 : Int)) ” &&
  “ ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (i > (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ”
  &&  (((a + ((i - 1) * sizeof(INT)))) # Int |-> ((Znth (i - 1) xs (0 : Int))))
  ** (intArray.missing_i a (i - 1) (0 : Int) m xs)
  ** (intArray.full b n ys)

noncomputable def median_partition_partial_solve_wit_16 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) <= (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : (i >= m)) (PreH5 : (j > (0 : Int))) (PreH6 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH7 : (j < n)) (PreH8 : (i > (0 : Int))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 100000)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= (m + n))) (PreH14 : (m <= n)) (PreH15 : (((@Zlength Int) (xs)) = m)) (PreH16 : (((@Zlength Int) (ys)) = n)) (PreH17 : (increasing xs)) (PreH18 : (increasing ys)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH21 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH22 : ((Z.rem (m + n) 2) <= 1)) (PreH23 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH24 : (half = (Z.quot ((m + n) + 1) 2))) (PreH25 : (1 <= half)) (PreH26 : (m <= half)) (PreH27 : (half <= n)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= m)) (PreH30 : ((0 : Int) <= j)) (PreH31 : (j <= n)) (PreH32 : ((i + j) = half)) (PreH33 : ((0 : Int) <= lo)) (PreH34 : (lo <= hi)) (PreH35 : (hi <= m)) (PreH36 : (lo <= i)) (PreH37 : (i <= hi)) (PreH38 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
|--
  “ ((Znth (i - 1) xs (0 : Int)) <= (Znth (j - 1) ys (0 : Int))) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ (i >= m) ” &&
  “ (j > (0 : Int)) ” &&
  “ ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (i > (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ”
  &&  (((b + ((j - 1) * sizeof(INT)))) # Int |-> ((Znth (j - 1) ys (0 : Int))))
  ** (intArray.missing_i b (j - 1) (0 : Int) n ys)
  ** (intArray.full a m xs)

noncomputable def median_partition_partial_solve_wit_17 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) <= (Znth (j - 1) ys (0 : Int)))) (PreH2 : (j ≠ (0 : Int))) (PreH3 : (i ≠ (0 : Int))) (PreH4 : ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int)))) (PreH5 : (i < m)) (PreH6 : (j > (0 : Int))) (PreH7 : ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int)))) (PreH8 : (j < n)) (PreH9 : (i > (0 : Int))) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 100000)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= (m + n))) (PreH15 : (m <= n)) (PreH16 : (((@Zlength Int) (xs)) = m)) (PreH17 : (((@Zlength Int) (ys)) = n)) (PreH18 : (increasing xs)) (PreH19 : (increasing ys)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH22 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH23 : ((Z.rem (m + n) 2) <= 1)) (PreH24 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH25 : (half = (Z.quot ((m + n) + 1) 2))) (PreH26 : (1 <= half)) (PreH27 : (m <= half)) (PreH28 : (half <= n)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= m)) (PreH31 : ((0 : Int) <= j)) (PreH32 : (j <= n)) (PreH33 : ((i + j) = half)) (PreH34 : ((0 : Int) <= lo)) (PreH35 : (lo <= hi)) (PreH36 : (hi <= m)) (PreH37 : (lo <= i)) (PreH38 : (i <= hi)) (PreH39 : (SearchBounds xs ys lo hi)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
|--
  “ ((Znth (i - 1) xs (0 : Int)) <= (Znth (j - 1) ys (0 : Int))) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ ((Znth (j - 1) ys (0 : Int)) <= (Znth i xs (0 : Int))) ” &&
  “ (i < m) ” &&
  “ (j > (0 : Int)) ” &&
  “ ((Znth (i - 1) xs (0 : Int)) <= (Znth j ys (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (i > (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ”
  &&  (((b + ((j - 1) * sizeof(INT)))) # Int |-> ((Znth (j - 1) ys (0 : Int))))
  ** (intArray.missing_i b (j - 1) (0 : Int) n ys)
  ** (intArray.full a m xs)

noncomputable def median_partition_partial_solve_wit_18 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : (i = m)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (m <= n)) (PreH8 : (((@Zlength Int) (xs)) = m)) (PreH9 : (((@Zlength Int) (ys)) = n)) (PreH10 : (increasing xs)) (PreH11 : (increasing ys)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH14 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH15 : ((Z.rem (m + n) 2) <= 1)) (PreH16 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH17 : (half = (Z.quot ((m + n) + 1) 2))) (PreH18 : (1 <= half)) (PreH19 : (m <= half)) (PreH20 : (half <= n)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= m)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= n)) (PreH25 : ((i + j) = half)) (PreH26 : ((0 : Int) <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= m)) (PreH29 : (lo <= i)) (PreH30 : (i <= hi)) (PreH31 : (SearchBounds xs ys lo hi)) (PreH32 : (PartitionOK xs ys i j)) (PreH33 : ((Z.rem (m + n) 2) = (0 : Int))) (PreH34 : ((i + j) < (m + n))) (PreH35 : (PartitionLeft xs ys i j left)) (PreH36 : ((-1000000) <= left)) (PreH37 : (left <= 1000000)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (i = m) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ” &&
  “ (PartitionOK xs ys i j) ” &&
  “ ((Z.rem (m + n) 2) = (0 : Int)) ” &&
  “ ((i + j) < (m + n)) ” &&
  “ (PartitionLeft xs ys i j left) ” &&
  “ ((-1000000) <= left) ” &&
  “ (left <= 1000000) ”
  &&  (((b + (j * sizeof(INT)))) # Int |-> ((Znth j ys (0 : Int))))
  ** (intArray.missing_i b j (0 : Int) n ys)
  ** (intArray.full a m xs)

noncomputable def median_partition_partial_solve_wit_19 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : (j = n)) (PreH2 : (i ≠ m)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= (m + n))) (PreH8 : (m <= n)) (PreH9 : (((@Zlength Int) (xs)) = m)) (PreH10 : (((@Zlength Int) (ys)) = n)) (PreH11 : (increasing xs)) (PreH12 : (increasing ys)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH15 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH16 : ((Z.rem (m + n) 2) <= 1)) (PreH17 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH18 : (half = (Z.quot ((m + n) + 1) 2))) (PreH19 : (1 <= half)) (PreH20 : (m <= half)) (PreH21 : (half <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= m)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= n)) (PreH26 : ((i + j) = half)) (PreH27 : ((0 : Int) <= lo)) (PreH28 : (lo <= hi)) (PreH29 : (hi <= m)) (PreH30 : (lo <= i)) (PreH31 : (i <= hi)) (PreH32 : (SearchBounds xs ys lo hi)) (PreH33 : (PartitionOK xs ys i j)) (PreH34 : ((Z.rem (m + n) 2) = (0 : Int))) (PreH35 : ((i + j) < (m + n))) (PreH36 : (PartitionLeft xs ys i j left)) (PreH37 : ((-1000000) <= left)) (PreH38 : (left <= 1000000)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (j = n) ” &&
  “ (i ≠ m) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ” &&
  “ (PartitionOK xs ys i j) ” &&
  “ ((Z.rem (m + n) 2) = (0 : Int)) ” &&
  “ ((i + j) < (m + n)) ” &&
  “ (PartitionLeft xs ys i j left) ” &&
  “ ((-1000000) <= left) ” &&
  “ (left <= 1000000) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i xs (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) m xs)
  ** (intArray.full b n ys)

noncomputable def median_partition_partial_solve_wit_20 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : (j ≠ n)) (PreH2 : (i ≠ m)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= (m + n))) (PreH8 : (m <= n)) (PreH9 : (((@Zlength Int) (xs)) = m)) (PreH10 : (((@Zlength Int) (ys)) = n)) (PreH11 : (increasing xs)) (PreH12 : (increasing ys)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH15 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH16 : ((Z.rem (m + n) 2) <= 1)) (PreH17 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH18 : (half = (Z.quot ((m + n) + 1) 2))) (PreH19 : (1 <= half)) (PreH20 : (m <= half)) (PreH21 : (half <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= m)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= n)) (PreH26 : ((i + j) = half)) (PreH27 : ((0 : Int) <= lo)) (PreH28 : (lo <= hi)) (PreH29 : (hi <= m)) (PreH30 : (lo <= i)) (PreH31 : (i <= hi)) (PreH32 : (SearchBounds xs ys lo hi)) (PreH33 : (PartitionOK xs ys i j)) (PreH34 : ((Z.rem (m + n) 2) = (0 : Int))) (PreH35 : ((i + j) < (m + n))) (PreH36 : (PartitionLeft xs ys i j left)) (PreH37 : ((-1000000) <= left)) (PreH38 : (left <= 1000000)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (j ≠ n) ” &&
  “ (i ≠ m) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ” &&
  “ (PartitionOK xs ys i j) ” &&
  “ ((Z.rem (m + n) 2) = (0 : Int)) ” &&
  “ ((i + j) < (m + n)) ” &&
  “ (PartitionLeft xs ys i j left) ” &&
  “ ((-1000000) <= left) ” &&
  “ (left <= 1000000) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i xs (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) m xs)
  ** (intArray.full b n ys)

noncomputable def median_partition_partial_solve_wit_21 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : (j ≠ n)) (PreH2 : (i ≠ m)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= (m + n))) (PreH8 : (m <= n)) (PreH9 : (((@Zlength Int) (xs)) = m)) (PreH10 : (((@Zlength Int) (ys)) = n)) (PreH11 : (increasing xs)) (PreH12 : (increasing ys)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH15 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH16 : ((Z.rem (m + n) 2) <= 1)) (PreH17 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH18 : (half = (Z.quot ((m + n) + 1) 2))) (PreH19 : (1 <= half)) (PreH20 : (m <= half)) (PreH21 : (half <= n)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= m)) (PreH24 : ((0 : Int) <= j)) (PreH25 : (j <= n)) (PreH26 : ((i + j) = half)) (PreH27 : ((0 : Int) <= lo)) (PreH28 : (lo <= hi)) (PreH29 : (hi <= m)) (PreH30 : (lo <= i)) (PreH31 : (i <= hi)) (PreH32 : (SearchBounds xs ys lo hi)) (PreH33 : (PartitionOK xs ys i j)) (PreH34 : ((Z.rem (m + n) 2) = (0 : Int))) (PreH35 : ((i + j) < (m + n))) (PreH36 : (PartitionLeft xs ys i j left)) (PreH37 : ((-1000000) <= left)) (PreH38 : (left <= 1000000)) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (j ≠ n) ” &&
  “ (i ≠ m) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ” &&
  “ (PartitionOK xs ys i j) ” &&
  “ ((Z.rem (m + n) 2) = (0 : Int)) ” &&
  “ ((i + j) < (m + n)) ” &&
  “ (PartitionLeft xs ys i j left) ” &&
  “ ((-1000000) <= left) ” &&
  “ (left <= 1000000) ”
  &&  (((b + (j * sizeof(INT)))) # Int |-> ((Znth j ys (0 : Int))))
  ** (intArray.missing_i b j (0 : Int) n ys)
  ** (intArray.full a m xs)

noncomputable def median_partition_partial_solve_wit_22 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : ((Znth i xs (0 : Int)) < (Znth j ys (0 : Int)))) (PreH2 : (j ≠ n)) (PreH3 : (i ≠ m)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= (m + n))) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (xs)) = m)) (PreH11 : (((@Zlength Int) (ys)) = n)) (PreH12 : (increasing xs)) (PreH13 : (increasing ys)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH16 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH17 : ((Z.rem (m + n) 2) <= 1)) (PreH18 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH19 : (half = (Z.quot ((m + n) + 1) 2))) (PreH20 : (1 <= half)) (PreH21 : (m <= half)) (PreH22 : (half <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= m)) (PreH25 : ((0 : Int) <= j)) (PreH26 : (j <= n)) (PreH27 : ((i + j) = half)) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= hi)) (PreH30 : (hi <= m)) (PreH31 : (lo <= i)) (PreH32 : (i <= hi)) (PreH33 : (SearchBounds xs ys lo hi)) (PreH34 : (PartitionOK xs ys i j)) (PreH35 : ((Z.rem (m + n) 2) = (0 : Int))) (PreH36 : ((i + j) < (m + n))) (PreH37 : (PartitionLeft xs ys i j left)) (PreH38 : ((-1000000) <= left)) (PreH39 : (left <= 1000000)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
|--
  “ ((Znth i xs (0 : Int)) < (Znth j ys (0 : Int))) ” &&
  “ (j ≠ n) ” &&
  “ (i ≠ m) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ” &&
  “ (PartitionOK xs ys i j) ” &&
  “ ((Z.rem (m + n) 2) = (0 : Int)) ” &&
  “ ((i + j) < (m + n)) ” &&
  “ (PartitionLeft xs ys i j left) ” &&
  “ ((-1000000) <= left) ” &&
  “ (left <= 1000000) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i xs (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) m xs)
  ** (intArray.full b n ys)

noncomputable def median_partition_partial_solve_wit_23 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (half : Int) (i : Int) (j : Int) (lo : Int) (hi : Int) (left : Int) ,
forall (PreH1 : ((Znth i xs (0 : Int)) >= (Znth j ys (0 : Int)))) (PreH2 : (j ≠ n)) (PreH3 : (i ≠ m)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 100000)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= (m + n))) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (xs)) = m)) (PreH11 : (((@Zlength Int) (ys)) = n)) (PreH12 : (increasing xs)) (PreH13 : (increasing ys)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) (PreH16 : ((0 : Int) <= (Z.rem (m + n) 2))) (PreH17 : ((Z.rem (m + n) 2) <= 1)) (PreH18 : ((m + n) = ((2 * half) - (Z.rem (m + n) 2)))) (PreH19 : (half = (Z.quot ((m + n) + 1) 2))) (PreH20 : (1 <= half)) (PreH21 : (m <= half)) (PreH22 : (half <= n)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= m)) (PreH25 : ((0 : Int) <= j)) (PreH26 : (j <= n)) (PreH27 : ((i + j) = half)) (PreH28 : ((0 : Int) <= lo)) (PreH29 : (lo <= hi)) (PreH30 : (hi <= m)) (PreH31 : (lo <= i)) (PreH32 : (i <= hi)) (PreH33 : (SearchBounds xs ys lo hi)) (PreH34 : (PartitionOK xs ys i j)) (PreH35 : ((Z.rem (m + n) 2) = (0 : Int))) (PreH36 : ((i + j) < (m + n))) (PreH37 : (PartitionLeft xs ys i j left)) (PreH38 : ((-1000000) <= left)) (PreH39 : (left <= 1000000)) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
|--
  “ ((Znth i xs (0 : Int)) >= (Znth j ys (0 : Int))) ” &&
  “ (j ≠ n) ” &&
  “ (i ≠ m) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (xs)) = m) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ ((0 : Int) <= (Z.rem (m + n) 2)) ” &&
  “ ((Z.rem (m + n) 2) <= 1) ” &&
  “ ((m + n) = ((2 * half) - (Z.rem (m + n) 2))) ” &&
  “ (half = (Z.quot ((m + n) + 1) 2)) ” &&
  “ (1 <= half) ” &&
  “ (m <= half) ” &&
  “ (half <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ ((i + j) = half) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= m) ” &&
  “ (lo <= i) ” &&
  “ (i <= hi) ” &&
  “ (SearchBounds xs ys lo hi) ” &&
  “ (PartitionOK xs ys i j) ” &&
  “ ((Z.rem (m + n) 2) = (0 : Int)) ” &&
  “ ((i + j) < (m + n)) ” &&
  “ (PartitionLeft xs ys i j left) ” &&
  “ ((-1000000) <= left) ” &&
  “ (left <= 1000000) ”
  &&  (((b + (j * sizeof(INT)))) # Int |-> ((Znth j ys (0 : Int))))
  ** (intArray.missing_i b j (0 : Int) n ys)
  ** (intArray.full a m xs)

noncomputable def median_two_sorted_arrays_return_wit_1 : Prop :=
  (
forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (retval : Int) ,
forall (PreH1 : (MedianTwice ys xs retval)) (PreH2 : (m > n)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= (m + n))) (PreH8 : (increasing xs)) (PreH9 : (increasing ys)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  (intArray.full b n ys)
  ** (intArray.full a m xs)
|--
  “ (MedianTwice xs ys retval) ”
  &&  (intArray.full a m xs)
  ** (intArray.full b n ys)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (retval : Int) ,
forall (PreH1 : (MedianTwice ys xs retval)) (PreH2 : (m > n)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= (m + n))) (PreH8 : (increasing xs)) (PreH9 : (increasing ys)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  TT && emp 
|--
  “ (MedianTwice xs ys retval) ”
  &&  emp
)

noncomputable def median_two_sorted_arrays_return_wit_1_split_goal_1 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (m : Int) (n : Int) (retval : Int) ,
forall (PreH1 : (MedianTwice ys xs retval)) (PreH2 : (m > n)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= (m + n))) (PreH8 : (increasing xs)) (PreH9 : (increasing ys)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  (MedianTwice xs ys retval)

noncomputable def median_two_sorted_arrays_return_wit_2 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) (retval : Int) ,
forall (PreH1 : (MedianTwice xs ys retval)) (PreH2 : (m <= n)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 100000)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= (m + n))) (PreH8 : (increasing xs)) (PreH9 : (increasing ys)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ (MedianTwice xs ys retval) ”
  &&  (intArray.full a m xs)
  ** (intArray.full b n ys)

noncomputable def median_two_sorted_arrays_partial_solve_wit_1 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) ,
forall (PreH1 : (m <= n)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (increasing xs)) (PreH8 : (increasing ys)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (m <= n) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ (m <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ”
  &&  (intArray.full a m xs)
  ** (intArray.full b n ys)

noncomputable def median_two_sorted_arrays_partial_solve_wit_2 : Prop :=
  forall (xs : (List Int)) (ys : (List Int)) (a : Int) (m : Int) (b : Int) (n : Int) ,
forall (PreH1 : (m > n)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (m <= 100000)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= (m + n))) (PreH7 : (increasing xs)) (PreH8 : (increasing ys)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000)))) ,
  (intArray.full a m xs)
  ** (intArray.full b n ys)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ (1 <= (n + m)) ” &&
  “ (n <= m) ” &&
  “ (increasing ys) ” &&
  “ (increasing xs) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ (m > n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 100000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= (m + n)) ” &&
  “ (increasing xs) ” &&
  “ (increasing ys) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((-1000000) <= (Znth k xs (0 : Int))) ∧ ((Znth k xs (0 : Int)) <= 1000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-1000000) <= (Znth k ys (0 : Int))) ∧ ((Znth k ys (0 : Int)) <= 1000000))) ”
  &&  (intArray.full b n ys)
  ** (intArray.full a m xs)


structure VC_Correct : Type where
  proof_of_median_partition_safety_wit_1 : median_partition_safety_wit_1
  proof_of_median_partition_safety_wit_2 : median_partition_safety_wit_2
  proof_of_median_partition_safety_wit_3 : median_partition_safety_wit_3
  proof_of_median_partition_safety_wit_4 : median_partition_safety_wit_4
  proof_of_median_partition_safety_wit_5 : median_partition_safety_wit_5
  proof_of_median_partition_safety_wit_6 : median_partition_safety_wit_6
  proof_of_median_partition_safety_wit_8 : median_partition_safety_wit_8
  proof_of_median_partition_safety_wit_9 : median_partition_safety_wit_9
  proof_of_median_partition_safety_wit_10 : median_partition_safety_wit_10
  proof_of_median_partition_safety_wit_12 : median_partition_safety_wit_12
  proof_of_median_partition_safety_wit_13 : median_partition_safety_wit_13
  proof_of_median_partition_safety_wit_14 : median_partition_safety_wit_14
  proof_of_median_partition_safety_wit_15 : median_partition_safety_wit_15
  proof_of_median_partition_safety_wit_16 : median_partition_safety_wit_16
  proof_of_median_partition_safety_wit_17 : median_partition_safety_wit_17
  proof_of_median_partition_safety_wit_18 : median_partition_safety_wit_18
  proof_of_median_partition_safety_wit_19 : median_partition_safety_wit_19
  proof_of_median_partition_safety_wit_20 : median_partition_safety_wit_20
  proof_of_median_partition_safety_wit_21 : median_partition_safety_wit_21
  proof_of_median_partition_safety_wit_22 : median_partition_safety_wit_22
  proof_of_median_partition_safety_wit_23 : median_partition_safety_wit_23
  proof_of_median_partition_safety_wit_24 : median_partition_safety_wit_24
  proof_of_median_partition_safety_wit_25 : median_partition_safety_wit_25
  proof_of_median_partition_safety_wit_26 : median_partition_safety_wit_26
  proof_of_median_partition_safety_wit_27 : median_partition_safety_wit_27
  proof_of_median_partition_safety_wit_28 : median_partition_safety_wit_28
  proof_of_median_partition_safety_wit_29 : median_partition_safety_wit_29
  proof_of_median_partition_safety_wit_30 : median_partition_safety_wit_30
  proof_of_median_partition_safety_wit_31 : median_partition_safety_wit_31
  proof_of_median_partition_safety_wit_32 : median_partition_safety_wit_32
  proof_of_median_partition_safety_wit_33 : median_partition_safety_wit_33
  proof_of_median_partition_safety_wit_34 : median_partition_safety_wit_34
  proof_of_median_partition_safety_wit_35 : median_partition_safety_wit_35
  proof_of_median_partition_safety_wit_36 : median_partition_safety_wit_36
  proof_of_median_partition_safety_wit_37 : median_partition_safety_wit_37
  proof_of_median_partition_safety_wit_38 : median_partition_safety_wit_38
  proof_of_median_partition_safety_wit_39 : median_partition_safety_wit_39
  proof_of_median_partition_safety_wit_40 : median_partition_safety_wit_40
  proof_of_median_partition_safety_wit_41 : median_partition_safety_wit_41
  proof_of_median_partition_safety_wit_42 : median_partition_safety_wit_42
  proof_of_median_partition_safety_wit_43 : median_partition_safety_wit_43
  proof_of_median_partition_safety_wit_44 : median_partition_safety_wit_44
  proof_of_median_partition_safety_wit_45 : median_partition_safety_wit_45
  proof_of_median_partition_safety_wit_46 : median_partition_safety_wit_46
  proof_of_median_partition_safety_wit_47 : median_partition_safety_wit_47
  proof_of_median_partition_safety_wit_48 : median_partition_safety_wit_48
  proof_of_median_partition_safety_wit_49 : median_partition_safety_wit_49
  proof_of_median_partition_safety_wit_50 : median_partition_safety_wit_50
  proof_of_median_partition_safety_wit_51 : median_partition_safety_wit_51
  proof_of_median_partition_safety_wit_52 : median_partition_safety_wit_52
  proof_of_median_partition_safety_wit_53 : median_partition_safety_wit_53
  proof_of_median_partition_safety_wit_54 : median_partition_safety_wit_54
  proof_of_median_partition_safety_wit_55 : median_partition_safety_wit_55
  proof_of_median_partition_safety_wit_56 : median_partition_safety_wit_56
  proof_of_median_partition_safety_wit_57 : median_partition_safety_wit_57
  proof_of_median_partition_safety_wit_58 : median_partition_safety_wit_58
  proof_of_median_partition_safety_wit_59 : median_partition_safety_wit_59
  proof_of_median_partition_safety_wit_60 : median_partition_safety_wit_60
  proof_of_median_partition_safety_wit_61 : median_partition_safety_wit_61
  proof_of_median_partition_safety_wit_62 : median_partition_safety_wit_62
  proof_of_median_partition_safety_wit_63 : median_partition_safety_wit_63
  proof_of_median_partition_safety_wit_64 : median_partition_safety_wit_64
  proof_of_median_partition_safety_wit_65 : median_partition_safety_wit_65
  proof_of_median_partition_safety_wit_66 : median_partition_safety_wit_66
  proof_of_median_partition_safety_wit_67 : median_partition_safety_wit_67
  proof_of_median_partition_safety_wit_68 : median_partition_safety_wit_68
  proof_of_median_partition_safety_wit_69 : median_partition_safety_wit_69
  proof_of_median_partition_safety_wit_70 : median_partition_safety_wit_70
  proof_of_median_partition_safety_wit_71 : median_partition_safety_wit_71
  proof_of_median_partition_safety_wit_72 : median_partition_safety_wit_72
  proof_of_median_partition_safety_wit_73 : median_partition_safety_wit_73
  proof_of_median_partition_safety_wit_74 : median_partition_safety_wit_74
  proof_of_median_partition_partial_solve_wit_1 : median_partition_partial_solve_wit_1
  proof_of_median_partition_partial_solve_wit_2 : median_partition_partial_solve_wit_2
  proof_of_median_partition_partial_solve_wit_3 : median_partition_partial_solve_wit_3
  proof_of_median_partition_partial_solve_wit_4 : median_partition_partial_solve_wit_4
  proof_of_median_partition_partial_solve_wit_5 : median_partition_partial_solve_wit_5
  proof_of_median_partition_partial_solve_wit_6 : median_partition_partial_solve_wit_6
  proof_of_median_partition_partial_solve_wit_7 : median_partition_partial_solve_wit_7
  proof_of_median_partition_partial_solve_wit_8 : median_partition_partial_solve_wit_8
  proof_of_median_partition_partial_solve_wit_9 : median_partition_partial_solve_wit_9
  proof_of_median_partition_partial_solve_wit_10 : median_partition_partial_solve_wit_10
  proof_of_median_partition_partial_solve_wit_11 : median_partition_partial_solve_wit_11
  proof_of_median_partition_partial_solve_wit_12 : median_partition_partial_solve_wit_12
  proof_of_median_partition_partial_solve_wit_13 : median_partition_partial_solve_wit_13
  proof_of_median_partition_partial_solve_wit_14 : median_partition_partial_solve_wit_14
  proof_of_median_partition_partial_solve_wit_15 : median_partition_partial_solve_wit_15
  proof_of_median_partition_partial_solve_wit_16 : median_partition_partial_solve_wit_16
  proof_of_median_partition_partial_solve_wit_17 : median_partition_partial_solve_wit_17
  proof_of_median_partition_partial_solve_wit_18 : median_partition_partial_solve_wit_18
  proof_of_median_partition_partial_solve_wit_19 : median_partition_partial_solve_wit_19
  proof_of_median_partition_partial_solve_wit_20 : median_partition_partial_solve_wit_20
  proof_of_median_partition_partial_solve_wit_21 : median_partition_partial_solve_wit_21
  proof_of_median_partition_partial_solve_wit_22 : median_partition_partial_solve_wit_22
  proof_of_median_partition_partial_solve_wit_23 : median_partition_partial_solve_wit_23
  proof_of_median_two_sorted_arrays_return_wit_2 : median_two_sorted_arrays_return_wit_2
  proof_of_median_two_sorted_arrays_partial_solve_wit_1 : median_two_sorted_arrays_partial_solve_wit_1
  proof_of_median_two_sorted_arrays_partial_solve_wit_2 : median_two_sorted_arrays_partial_solve_wit_2
  proof_of_median_partition_safety_wit_7 : median_partition_safety_wit_7
  proof_of_median_partition_safety_wit_11 : median_partition_safety_wit_11
  proof_of_median_partition_entail_wit_1 : median_partition_entail_wit_1
  proof_of_median_partition_entail_wit_2 : median_partition_entail_wit_2
  proof_of_median_partition_entail_wit_3_1 : median_partition_entail_wit_3_1
  proof_of_median_partition_entail_wit_3_2 : median_partition_entail_wit_3_2
  proof_of_median_partition_entail_wit_3_3 : median_partition_entail_wit_3_3
  proof_of_median_partition_entail_wit_3_4 : median_partition_entail_wit_3_4
  proof_of_median_partition_entail_wit_3_5 : median_partition_entail_wit_3_5
  proof_of_median_partition_entail_wit_3_6 : median_partition_entail_wit_3_6
  proof_of_median_partition_entail_wit_3_7 : median_partition_entail_wit_3_7
  proof_of_median_partition_entail_wit_4 : median_partition_entail_wit_4
  proof_of_median_partition_entail_wit_5_1 : median_partition_entail_wit_5_1
  proof_of_median_partition_entail_wit_5_2 : median_partition_entail_wit_5_2
  proof_of_median_partition_entail_wit_5_3 : median_partition_entail_wit_5_3
  proof_of_median_partition_entail_wit_5_4 : median_partition_entail_wit_5_4
  proof_of_median_partition_entail_wit_6_1 : median_partition_entail_wit_6_1
  proof_of_median_partition_entail_wit_6_2 : median_partition_entail_wit_6_2
  proof_of_median_partition_entail_wit_6_3 : median_partition_entail_wit_6_3
  proof_of_median_partition_return_wit_1 : median_partition_return_wit_1
  proof_of_median_partition_return_wit_2 : median_partition_return_wit_2
  proof_of_median_partition_return_wit_3 : median_partition_return_wit_3
  proof_of_median_two_sorted_arrays_return_wit_1 : median_two_sorted_arrays_return_wit_1

end SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_goal
