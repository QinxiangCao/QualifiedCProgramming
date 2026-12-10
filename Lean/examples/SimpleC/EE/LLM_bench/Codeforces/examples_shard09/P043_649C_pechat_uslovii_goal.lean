import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib
import AUXLib.MonotonicList

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib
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
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation page_counts l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (x >= (0 : Int))) (PreH4 : (y >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i page_counts (0 : Int))) ∧ ((Znth i page_counts (0 : Int)) <= 10000)))) (PreH8 : (n = ((@Zlength Int) (page_counts)))) ,
  ((( &( "served" ) )) # Int |->_)
  ** (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation page_counts l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (x >= (0 : Int))) (PreH4 : (y >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i page_counts (0 : Int))) ∧ ((Znth i page_counts (0 : Int)) <= 10000)))) (PreH8 : (n = ((@Zlength Int) (page_counts)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "served" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full a n l1)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "y" ) )) # Int64 |-> (y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (sorted_pages)) = n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (served = i)) (PreH8 : ((0 : Int) <= x_2)) (PreH9 : (x_2 <= x)) (PreH10 : ((0 : Int) <= y_2)) (PreH11 : (y_2 <= y)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH13 : (Permutation page_counts sorted_pages)) (PreH14 : ( AUXLib.mono_nondec  sorted_pages)) (PreH15 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |->_)
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> (x_2))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ (((Znth i sorted_pages (0 : Int)) ≠ (-9223372036854775808)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (sorted_pages)) = n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (served = i)) (PreH8 : ((0 : Int) <= x_2)) (PreH9 : (x_2 <= x)) (PreH10 : ((0 : Int) <= y_2)) (PreH11 : (y_2 <= y)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH13 : (Permutation page_counts sorted_pages)) (PreH14 : ( AUXLib.mono_nondec  sorted_pages)) (PreH15 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |->_)
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> (x_2))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> (x_2))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> (x_2))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((x_2 - x_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (x_2 - x_2)) ”

noncomputable def solver_safety_wit_6 : Prop :=
  (
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> (x_2))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))) ”
) ∨
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> (x_2))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))) ”
)

noncomputable def solver_safety_wit_6_split_goal_1 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> (x_2))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_6_split_goal_2 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> (x_2))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((-9223372036854775808) <= (x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))) ”

noncomputable def solver_safety_wit_7 : Prop :=
  (
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> (x_2))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i sorted_pages (0 : Int)) - (2 * x_2))) ”
) ∨
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> (x_2))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i sorted_pages (0 : Int)) - (2 * x_2))) ”
)

noncomputable def solver_safety_wit_7_split_goal_1 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> (x_2))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_7_split_goal_2 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> (x_2))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((-9223372036854775808) <= ((Znth i sorted_pages (0 : Int)) - (2 * x_2))) ”

noncomputable def solver_safety_wit_8 : Prop :=
  (
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> (x_2))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((2 * x_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * x_2)) ”
) ∨
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> (x_2))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((2 * x_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * x_2)) ”
)

noncomputable def solver_safety_wit_8_split_goal_1 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> (x_2))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((2 * x_2) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_8_split_goal_2 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> (x_2))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((-9223372036854775808) <= (2 * x_2)) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> (x_2))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_10 : Prop :=
  (
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)))) ”
) ∨
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)))) ”
)

noncomputable def solver_safety_wit_10_split_goal_1 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_10_split_goal_2 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((-9223372036854775808) <= ((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)))) ”

noncomputable def solver_safety_wit_11 : Prop :=
  (
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) ”
) ∨
(
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) ”
)

noncomputable def solver_safety_wit_11_split_goal_1 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_11_split_goal_2 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((-9223372036854775808) <= (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> ((Znth i sorted_pages (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> (x_2))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> (((Znth i sorted_pages (0 : Int)) - (2 * x_2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_14 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted_pages)) = n)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : ((0 : Int) <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : ((0 : Int) <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages)) (PreH15 : ( AUXLib.mono_nondec  sorted_pages)) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_15 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) <= y_2)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > (0 : Int))) (PreH3 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (sorted_pages)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : ((0 : Int) <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : ((0 : Int) <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages)) (PreH17 : ( AUXLib.mono_nondec  sorted_pages)) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> (x_2))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> (((Znth i sorted_pages (0 : Int)) - (2 * x_2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * x_2))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * x_2)))) ”

noncomputable def solver_safety_wit_16 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= y_2)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH3 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (sorted_pages)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : ((0 : Int) <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : ((0 : Int) <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages)) (PreH17 : ( AUXLib.mono_nondec  sorted_pages)) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))))) ”

noncomputable def solver_safety_wit_17 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > y_2)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > (0 : Int))) (PreH3 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (sorted_pages)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : ((0 : Int) <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : ((0 : Int) <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages)) (PreH17 : ( AUXLib.mono_nondec  sorted_pages)) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> (x_2))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> (((Znth i sorted_pages (0 : Int)) - (2 * x_2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > y_2)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH3 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (sorted_pages)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : ((0 : Int) <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : ((0 : Int) <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages)) (PreH17 : ( AUXLib.mono_nondec  sorted_pages)) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) = 1)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > y_2)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH4 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (((@Zlength Int) (sorted_pages)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (served = i)) (PreH12 : ((0 : Int) <= x_2)) (PreH13 : (x_2 <= x)) (PreH14 : ((0 : Int) <= y_2)) (PreH15 : (y_2 <= y)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH17 : (Permutation page_counts sorted_pages)) (PreH18 : ( AUXLib.mono_nondec  sorted_pages)) (PreH19 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_20 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) = 1)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > y_2)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > (0 : Int))) (PreH4 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (((@Zlength Int) (sorted_pages)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (served = i)) (PreH12 : ((0 : Int) <= x_2)) (PreH13 : (x_2 <= x)) (PreH14 : ((0 : Int) <= y_2)) (PreH15 : (y_2 <= y)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH17 : (Permutation page_counts sorted_pages)) (PreH18 : ( AUXLib.mono_nondec  sorted_pages)) (PreH19 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> (x_2))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> (((Znth i sorted_pages (0 : Int)) - (2 * x_2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_21 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((x_2 - x_2) > (0 : Int))) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) = 1)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > y_2)) (PreH4 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > (0 : Int))) (PreH5 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (sorted_pages)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : ((0 : Int) <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : ((0 : Int) <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages)) (PreH19 : ( AUXLib.mono_nondec  sorted_pages)) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> (x_2))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> (((Znth i sorted_pages (0 : Int)) - (2 * x_2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ False ”

noncomputable def solver_safety_wit_22 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) > (0 : Int))) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) = 1)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > y_2)) (PreH4 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH5 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (sorted_pages)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : ((0 : Int) <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : ((0 : Int) <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages)) (PreH19 : ( AUXLib.mono_nondec  sorted_pages)) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ (((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) - 1)) ”

noncomputable def solver_safety_wit_23 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) > (0 : Int))) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) = 1)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > y_2)) (PreH4 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH5 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (sorted_pages)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : ((0 : Int) <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : ((0 : Int) <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages)) (PreH19 : ( AUXLib.mono_nondec  sorted_pages)) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) <= y_2)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > (0 : Int))) (PreH3 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (sorted_pages)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : ((0 : Int) <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : ((0 : Int) <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages)) (PreH17 : ( AUXLib.mono_nondec  sorted_pages)) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> (x_2))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> (((Znth i sorted_pages (0 : Int)) - (2 * x_2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> ((y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * x_2)))))
|--
  “ ((served + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (served + 1)) ”

noncomputable def solver_safety_wit_25 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) <= y_2)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > (0 : Int))) (PreH3 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (sorted_pages)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : ((0 : Int) <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : ((0 : Int) <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages)) (PreH17 : ( AUXLib.mono_nondec  sorted_pages)) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> (x_2))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> (((Znth i sorted_pages (0 : Int)) - (2 * x_2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> ((y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * x_2)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_26 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= y_2)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH3 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (sorted_pages)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : ((0 : Int) <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : ((0 : Int) <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages)) (PreH17 : ( AUXLib.mono_nondec  sorted_pages)) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> ((y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))))))
|--
  “ ((served + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (served + 1)) ”

noncomputable def solver_safety_wit_27 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= y_2)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH3 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (sorted_pages)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : ((0 : Int) <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : ((0 : Int) <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages)) (PreH17 : ( AUXLib.mono_nondec  sorted_pages)) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> ((y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_28 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) > (0 : Int))) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) = 1)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > y_2)) (PreH4 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH5 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (sorted_pages)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : ((0 : Int) <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : ((0 : Int) <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages)) (PreH19 : ( AUXLib.mono_nondec  sorted_pages)) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> (((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) - 1)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((served + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (served + 1)) ”

noncomputable def solver_safety_wit_29 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) > (0 : Int))) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) = 1)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > y_2)) (PreH4 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH5 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (sorted_pages)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : ((0 : Int) <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : ((0 : Int) <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages)) (PreH19 : ( AUXLib.mono_nondec  sorted_pages)) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> (((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) - 1)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_30 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) <= (0 : Int))) (PreH2 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted_pages)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : ((0 : Int) <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : ((0 : Int) <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages)) (PreH16 : ( AUXLib.mono_nondec  sorted_pages)) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> (x_2))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> (((Znth i sorted_pages (0 : Int)) - (2 * x_2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((served + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (served + 1)) ”

noncomputable def solver_safety_wit_31 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) <= (0 : Int))) (PreH2 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted_pages)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : ((0 : Int) <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : ((0 : Int) <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages)) (PreH16 : ( AUXLib.mono_nondec  sorted_pages)) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> (x_2))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> (((Znth i sorted_pages (0 : Int)) - (2 * x_2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_32 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= (0 : Int))) (PreH2 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted_pages)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : ((0 : Int) <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : ((0 : Int) <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages)) (PreH16 : ( AUXLib.mono_nondec  sorted_pages)) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((served + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (served + 1)) ”

noncomputable def solver_safety_wit_33 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= (0 : Int))) (PreH2 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted_pages)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : ((0 : Int) <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : ((0 : Int) <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages)) (PreH16 : ( AUXLib.mono_nondec  sorted_pages)) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((( &( "use" ) )) # Int64 |-> ((Z.quot (Znth i sorted_pages (0 : Int)) 2)))
  ** (intArray.full a n sorted_pages)
  ** ((( &( "pages" ) )) # Int64 |-> (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> (served))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_34 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) <= y_2)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > (0 : Int))) (PreH3 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (sorted_pages)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : ((0 : Int) <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : ((0 : Int) <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages)) (PreH17 : ( AUXLib.mono_nondec  sorted_pages)) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (intArray.full a n sorted_pages)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> ((served + 1)))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> ((y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * x_2)))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_35 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) <= y_2)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > (0 : Int))) (PreH3 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (sorted_pages)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : ((0 : Int) <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : ((0 : Int) <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages)) (PreH17 : ( AUXLib.mono_nondec  sorted_pages)) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (intArray.full a n sorted_pages)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> ((served + 1)))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> ((y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * x_2)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_36 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= y_2)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH3 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (sorted_pages)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : ((0 : Int) <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : ((0 : Int) <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages)) (PreH17 : ( AUXLib.mono_nondec  sorted_pages)) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (intArray.full a n sorted_pages)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> ((served + 1)))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> ((y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_37 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= y_2)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH3 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (sorted_pages)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : ((0 : Int) <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : ((0 : Int) <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages)) (PreH17 : ( AUXLib.mono_nondec  sorted_pages)) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (intArray.full a n sorted_pages)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> ((served + 1)))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> ((y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_38 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) > (0 : Int))) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) = 1)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > y_2)) (PreH4 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH5 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (sorted_pages)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : ((0 : Int) <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : ((0 : Int) <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages)) (PreH19 : ( AUXLib.mono_nondec  sorted_pages)) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (intArray.full a n sorted_pages)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> ((served + 1)))
  ** ((( &( "x" ) )) # Int64 |-> (((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) - 1)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_39 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) > (0 : Int))) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) = 1)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > y_2)) (PreH4 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH5 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (sorted_pages)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : ((0 : Int) <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : ((0 : Int) <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages)) (PreH19 : ( AUXLib.mono_nondec  sorted_pages)) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (intArray.full a n sorted_pages)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> ((served + 1)))
  ** ((( &( "x" ) )) # Int64 |-> (((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) - 1)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_40 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) <= (0 : Int))) (PreH2 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted_pages)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : ((0 : Int) <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : ((0 : Int) <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages)) (PreH16 : ( AUXLib.mono_nondec  sorted_pages)) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (intArray.full a n sorted_pages)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> ((served + 1)))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_41 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) <= (0 : Int))) (PreH2 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted_pages)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : ((0 : Int) <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : ((0 : Int) <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages)) (PreH16 : ( AUXLib.mono_nondec  sorted_pages)) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (intArray.full a n sorted_pages)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> ((served + 1)))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - x_2)))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_42 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= (0 : Int))) (PreH2 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted_pages)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : ((0 : Int) <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : ((0 : Int) <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages)) (PreH16 : ( AUXLib.mono_nondec  sorted_pages)) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (intArray.full a n sorted_pages)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> ((served + 1)))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_43 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= (0 : Int))) (PreH2 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted_pages)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : ((0 : Int) <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : ((0 : Int) <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages)) (PreH16 : ( AUXLib.mono_nondec  sorted_pages)) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (intArray.full a n sorted_pages)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "served" ) )) # Int |-> ((served + 1)))
  ** ((( &( "x" ) )) # Int64 |-> ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))))
  ** ((( &( "y" ) )) # Int64 |-> (y_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation page_counts l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (x >= (0 : Int))) (PreH4 : (y >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i page_counts (0 : Int))) ∧ ((Znth i page_counts (0 : Int)) <= 10000)))) (PreH8 : (n = ((@Zlength Int) (page_counts)))) ,
  (intArray.full a n l1)
|--
  EX sorted_pages : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (sorted_pages)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= x) ” &&
  “ ((0 : Int) <= y) ” &&
  “ (y <= y) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000))) ” &&
  “ (Permutation page_counts sorted_pages) ” &&
  “ ( AUXLib.mono_nondec  sorted_pages) ” &&
  “ (PrefixResourceState sorted_pages x y (0 : Int) x y) ”
  &&  (intArray.full a n sorted_pages)
) ∨
(
forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation page_counts l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (x >= (0 : Int))) (PreH4 : (y >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i page_counts (0 : Int))) ∧ ((Znth i page_counts (0 : Int)) <= 10000)))) (PreH8 : (n = ((@Zlength Int) (page_counts)))) ,
  TT && emp 
|--
  “ (PrefixResourceState l1 x y (0 : Int) x y) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= 10000))) ” &&
  “ (((@Zlength Int) (l1)) = n) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation page_counts l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (x >= (0 : Int))) (PreH4 : (y >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i page_counts (0 : Int))) ∧ ((Znth i page_counts (0 : Int)) <= 10000)))) (PreH8 : (n = ((@Zlength Int) (page_counts)))) ,
  (PrefixResourceState l1 x y (0 : Int) x y)

noncomputable def solver_entail_wit_1_split_goal_2 : Prop :=
  forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation page_counts l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (x >= (0 : Int))) (PreH4 : (y >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i page_counts (0 : Int))) ∧ ((Znth i page_counts (0 : Int)) <= 10000)))) (PreH8 : (n = ((@Zlength Int) (page_counts)))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= 10000)))

noncomputable def solver_entail_wit_1_split_goal_3 : Prop :=
  forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation page_counts l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (x >= (0 : Int))) (PreH4 : (y >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i page_counts (0 : Int))) ∧ ((Znth i page_counts (0 : Int)) <= 10000)))) (PreH8 : (n = ((@Zlength Int) (page_counts)))) ,
  (((@Zlength Int) (l1)) = n)

noncomputable def solver_entail_wit_2_1 : Prop :=
  (
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) <= y_2)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > (0 : Int))) (PreH3 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (sorted_pages)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : ((0 : Int) <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : ((0 : Int) <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages)) (PreH17 : ( AUXLib.mono_nondec  sorted_pages)) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (intArray.full a n sorted_pages)
|--
  EX sorted_pages_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (sorted_pages_2)) = n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((served + 1) = (i + 1)) ” &&
  “ ((0 : Int) <= (x_2 - x_2)) ” &&
  “ ((x_2 - x_2) <= x) ” &&
  “ ((0 : Int) <= (y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * x_2)))) ” &&
  “ ((y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * x_2))) <= y) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages_2 (0 : Int))) ∧ ((Znth j sorted_pages_2 (0 : Int)) <= 10000))) ” &&
  “ (Permutation page_counts sorted_pages_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_pages_2) ” &&
  “ (PrefixResourceState sorted_pages_2 x y (i + 1) (x_2 - x_2) (y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * x_2)))) ”
  &&  (intArray.full a n sorted_pages_2)
) ∨
(
forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) <= y_2)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > (0 : Int))) (PreH3 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (sorted_pages)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : ((0 : Int) <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : ((0 : Int) <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages)) (PreH17 : ( AUXLib.mono_nondec  sorted_pages)) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  TT && emp 
|--
  “ (PrefixResourceState sorted_pages x y (i + 1) (x_2 - x_2) (y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * x_2)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 : Prop :=
  forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) <= y_2)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > (0 : Int))) (PreH3 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (sorted_pages)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : ((0 : Int) <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : ((0 : Int) <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages)) (PreH17 : ( AUXLib.mono_nondec  sorted_pages)) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (PrefixResourceState sorted_pages x y (i + 1) (x_2 - x_2) (y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * x_2))))

noncomputable def solver_entail_wit_2_2 : Prop :=
  (
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= y_2)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH3 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (sorted_pages)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : ((0 : Int) <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : ((0 : Int) <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages)) (PreH17 : ( AUXLib.mono_nondec  sorted_pages)) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (intArray.full a n sorted_pages)
|--
  EX sorted_pages_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (sorted_pages_2)) = n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((served + 1) = (i + 1)) ” &&
  “ ((0 : Int) <= (x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))) ” &&
  “ ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) <= x) ” &&
  “ ((0 : Int) <= (y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))))) ” &&
  “ ((y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)))) <= y) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages_2 (0 : Int))) ∧ ((Znth j sorted_pages_2 (0 : Int)) <= 10000))) ” &&
  “ (Permutation page_counts sorted_pages_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_pages_2) ” &&
  “ (PrefixResourceState sorted_pages_2 x y (i + 1) (x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) (y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))))) ”
  &&  (intArray.full a n sorted_pages_2)
) ∨
(
forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= y_2)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH3 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (sorted_pages)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : ((0 : Int) <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : ((0 : Int) <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages)) (PreH17 : ( AUXLib.mono_nondec  sorted_pages)) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  TT && emp 
|--
  “ (PrefixResourceState sorted_pages x y (i + 1) (x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) (y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))))) ” &&
  “ ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) <= x) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 : Prop :=
  forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= y_2)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH3 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (sorted_pages)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : ((0 : Int) <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : ((0 : Int) <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages)) (PreH17 : ( AUXLib.mono_nondec  sorted_pages)) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (PrefixResourceState sorted_pages x y (i + 1) (x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) (y_2 - ((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2)))))

noncomputable def solver_entail_wit_2_2_split_goal_2 : Prop :=
  forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= y_2)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH3 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Int) (sorted_pages)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : ((0 : Int) <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : ((0 : Int) <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages)) (PreH17 : ( AUXLib.mono_nondec  sorted_pages)) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) <= x)

noncomputable def solver_entail_wit_2_3 : Prop :=
  (
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) > (0 : Int))) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) = 1)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > y_2)) (PreH4 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH5 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (sorted_pages)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : ((0 : Int) <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : ((0 : Int) <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages)) (PreH19 : ( AUXLib.mono_nondec  sorted_pages)) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (intArray.full a n sorted_pages)
|--
  EX sorted_pages_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (sorted_pages_2)) = n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((served + 1) = (i + 1)) ” &&
  “ ((0 : Int) <= ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) - 1)) ” &&
  “ (((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) - 1) <= x) ” &&
  “ ((0 : Int) <= y_2) ” &&
  “ (y_2 <= y) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages_2 (0 : Int))) ∧ ((Znth j sorted_pages_2 (0 : Int)) <= 10000))) ” &&
  “ (Permutation page_counts sorted_pages_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_pages_2) ” &&
  “ (PrefixResourceState sorted_pages_2 x y (i + 1) ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) - 1) y_2) ”
  &&  (intArray.full a n sorted_pages_2)
) ∨
(
forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) > (0 : Int))) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) = 1)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > y_2)) (PreH4 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH5 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (sorted_pages)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : ((0 : Int) <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : ((0 : Int) <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages)) (PreH19 : ( AUXLib.mono_nondec  sorted_pages)) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  TT && emp 
|--
  “ (PrefixResourceState sorted_pages x y (i + 1) ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) - 1) y_2) ” &&
  “ (((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) - 1) <= x) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_3_split_goal_1 : Prop :=
  forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) > (0 : Int))) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) = 1)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > y_2)) (PreH4 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH5 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (sorted_pages)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : ((0 : Int) <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : ((0 : Int) <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages)) (PreH19 : ( AUXLib.mono_nondec  sorted_pages)) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (PrefixResourceState sorted_pages x y (i + 1) ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) - 1) y_2)

noncomputable def solver_entail_wit_2_3_split_goal_2 : Prop :=
  forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) > (0 : Int))) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) = 1)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > y_2)) (PreH4 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH5 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (sorted_pages)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : ((0 : Int) <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : ((0 : Int) <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages)) (PreH19 : ( AUXLib.mono_nondec  sorted_pages)) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) - 1) <= x)

noncomputable def solver_entail_wit_2_4 : Prop :=
  (
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) <= (0 : Int))) (PreH2 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted_pages)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : ((0 : Int) <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : ((0 : Int) <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages)) (PreH16 : ( AUXLib.mono_nondec  sorted_pages)) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (intArray.full a n sorted_pages)
|--
  EX sorted_pages_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (sorted_pages_2)) = n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((served + 1) = (i + 1)) ” &&
  “ ((0 : Int) <= (x_2 - x_2)) ” &&
  “ ((x_2 - x_2) <= x) ” &&
  “ ((0 : Int) <= y_2) ” &&
  “ (y_2 <= y) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages_2 (0 : Int))) ∧ ((Znth j sorted_pages_2 (0 : Int)) <= 10000))) ” &&
  “ (Permutation page_counts sorted_pages_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_pages_2) ” &&
  “ (PrefixResourceState sorted_pages_2 x y (i + 1) (x_2 - x_2) y_2) ”
  &&  (intArray.full a n sorted_pages_2)
) ∨
(
forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) <= (0 : Int))) (PreH2 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted_pages)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : ((0 : Int) <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : ((0 : Int) <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages)) (PreH16 : ( AUXLib.mono_nondec  sorted_pages)) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  TT && emp 
|--
  “ (PrefixResourceState sorted_pages x y (i + 1) (x_2 - x_2) y_2) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_4_split_goal_1 : Prop :=
  forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) <= (0 : Int))) (PreH2 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted_pages)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : ((0 : Int) <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : ((0 : Int) <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages)) (PreH16 : ( AUXLib.mono_nondec  sorted_pages)) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (PrefixResourceState sorted_pages x y (i + 1) (x_2 - x_2) y_2)

noncomputable def solver_entail_wit_2_5 : Prop :=
  (
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= (0 : Int))) (PreH2 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted_pages)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : ((0 : Int) <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : ((0 : Int) <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages)) (PreH16 : ( AUXLib.mono_nondec  sorted_pages)) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (intArray.full a n sorted_pages)
|--
  EX sorted_pages_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (sorted_pages_2)) = n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((served + 1) = (i + 1)) ” &&
  “ ((0 : Int) <= (x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2))) ” &&
  “ ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) <= x) ” &&
  “ ((0 : Int) <= y_2) ” &&
  “ (y_2 <= y) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages_2 (0 : Int))) ∧ ((Znth j sorted_pages_2 (0 : Int)) <= 10000))) ” &&
  “ (Permutation page_counts sorted_pages_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_pages_2) ” &&
  “ (PrefixResourceState sorted_pages_2 x y (i + 1) (x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) y_2) ”
  &&  (intArray.full a n sorted_pages_2)
) ∨
(
forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= (0 : Int))) (PreH2 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted_pages)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : ((0 : Int) <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : ((0 : Int) <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages)) (PreH16 : ( AUXLib.mono_nondec  sorted_pages)) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  TT && emp 
|--
  “ (PrefixResourceState sorted_pages x y (i + 1) (x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) y_2) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_5_split_goal_1 : Prop :=
  forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) <= (0 : Int))) (PreH2 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted_pages)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : ((0 : Int) <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : ((0 : Int) <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages)) (PreH16 : ( AUXLib.mono_nondec  sorted_pages)) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (PrefixResourceState sorted_pages x y (i + 1) (x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) y_2)

noncomputable def solver_entail_wit_3_1 : Prop :=
  (
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (sorted_pages)) = n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (served = i)) (PreH8 : ((0 : Int) <= x_2)) (PreH9 : (x_2 <= x)) (PreH10 : ((0 : Int) <= y_2)) (PreH11 : (y_2 <= y)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH13 : (Permutation page_counts sorted_pages)) (PreH14 : ( AUXLib.mono_nondec  sorted_pages)) (PreH15 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (intArray.full a n sorted_pages)
|--
  EX sorted_pages_2 : (List Int),
  “ ((0 : Int) <= served) ” &&
  “ (served <= n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y served) ” &&
  “ (Permutation page_counts sorted_pages_2) ”
  &&  (intArray.full a n sorted_pages_2)
) ∨
(
forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (sorted_pages)) = n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (served = i)) (PreH8 : ((0 : Int) <= x_2)) (PreH9 : (x_2 <= x)) (PreH10 : ((0 : Int) <= y_2)) (PreH11 : (y_2 <= y)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH13 : (Permutation page_counts sorted_pages)) (PreH14 : ( AUXLib.mono_nondec  sorted_pages)) (PreH15 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y i) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_1_split_goal_1 : Prop :=
  forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (sorted_pages)) = n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (served = i)) (PreH8 : ((0 : Int) <= x_2)) (PreH9 : (x_2 <= x)) (PreH10 : ((0 : Int) <= y_2)) (PreH11 : (y_2 <= y)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH13 : (Permutation page_counts sorted_pages)) (PreH14 : ( AUXLib.mono_nondec  sorted_pages)) (PreH15 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y i)

noncomputable def solver_entail_wit_3_2 : Prop :=
  (
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) ≠ 1)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > y_2)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH4 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (((@Zlength Int) (sorted_pages)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (served = i)) (PreH12 : ((0 : Int) <= x_2)) (PreH13 : (x_2 <= x)) (PreH14 : ((0 : Int) <= y_2)) (PreH15 : (y_2 <= y)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH17 : (Permutation page_counts sorted_pages)) (PreH18 : ( AUXLib.mono_nondec  sorted_pages)) (PreH19 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (intArray.full a n sorted_pages)
|--
  EX sorted_pages_2 : (List Int),
  “ ((0 : Int) <= served) ” &&
  “ (served <= n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y served) ” &&
  “ (Permutation page_counts sorted_pages_2) ”
  &&  (intArray.full a n sorted_pages_2)
) ∨
(
forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) ≠ 1)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > y_2)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH4 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (((@Zlength Int) (sorted_pages)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (served = i)) (PreH12 : ((0 : Int) <= x_2)) (PreH13 : (x_2 <= x)) (PreH14 : ((0 : Int) <= y_2)) (PreH15 : (y_2 <= y)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH17 : (Permutation page_counts sorted_pages)) (PreH18 : ( AUXLib.mono_nondec  sorted_pages)) (PreH19 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y i) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_2_split_goal_1 : Prop :=
  forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) ≠ 1)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > y_2)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH4 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (((@Zlength Int) (sorted_pages)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (served = i)) (PreH12 : ((0 : Int) <= x_2)) (PreH13 : (x_2 <= x)) (PreH14 : ((0 : Int) <= y_2)) (PreH15 : (y_2 <= y)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH17 : (Permutation page_counts sorted_pages)) (PreH18 : ( AUXLib.mono_nondec  sorted_pages)) (PreH19 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y i)

noncomputable def solver_entail_wit_3_3 : Prop :=
  (
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) ≠ 1)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > y_2)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > (0 : Int))) (PreH4 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (((@Zlength Int) (sorted_pages)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (served = i)) (PreH12 : ((0 : Int) <= x_2)) (PreH13 : (x_2 <= x)) (PreH14 : ((0 : Int) <= y_2)) (PreH15 : (y_2 <= y)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH17 : (Permutation page_counts sorted_pages)) (PreH18 : ( AUXLib.mono_nondec  sorted_pages)) (PreH19 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (intArray.full a n sorted_pages)
|--
  EX sorted_pages_2 : (List Int),
  “ ((0 : Int) <= served) ” &&
  “ (served <= n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y served) ” &&
  “ (Permutation page_counts sorted_pages_2) ”
  &&  (intArray.full a n sorted_pages_2)
) ∨
(
forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) ≠ 1)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > y_2)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > (0 : Int))) (PreH4 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (((@Zlength Int) (sorted_pages)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (served = i)) (PreH12 : ((0 : Int) <= x_2)) (PreH13 : (x_2 <= x)) (PreH14 : ((0 : Int) <= y_2)) (PreH15 : (y_2 <= y)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH17 : (Permutation page_counts sorted_pages)) (PreH18 : ( AUXLib.mono_nondec  sorted_pages)) (PreH19 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y i) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_3_split_goal_1 : Prop :=
  forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) ≠ 1)) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > y_2)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > (0 : Int))) (PreH4 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (((@Zlength Int) (sorted_pages)) = n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : (served = i)) (PreH12 : ((0 : Int) <= x_2)) (PreH13 : (x_2 <= x)) (PreH14 : ((0 : Int) <= y_2)) (PreH15 : (y_2 <= y)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH17 : (Permutation page_counts sorted_pages)) (PreH18 : ( AUXLib.mono_nondec  sorted_pages)) (PreH19 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y i)

noncomputable def solver_entail_wit_3_4 : Prop :=
  (
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((x_2 - x_2) <= (0 : Int))) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) = 1)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > y_2)) (PreH4 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > (0 : Int))) (PreH5 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (sorted_pages)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : ((0 : Int) <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : ((0 : Int) <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages)) (PreH19 : ( AUXLib.mono_nondec  sorted_pages)) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (intArray.full a n sorted_pages)
|--
  EX sorted_pages_2 : (List Int),
  “ ((0 : Int) <= served) ” &&
  “ (served <= n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y served) ” &&
  “ (Permutation page_counts sorted_pages_2) ”
  &&  (intArray.full a n sorted_pages_2)
) ∨
(
forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((x_2 - x_2) <= (0 : Int))) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) = 1)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > y_2)) (PreH4 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > (0 : Int))) (PreH5 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (sorted_pages)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : ((0 : Int) <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : ((0 : Int) <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages)) (PreH19 : ( AUXLib.mono_nondec  sorted_pages)) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y i) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_4_split_goal_1 : Prop :=
  forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((x_2 - x_2) <= (0 : Int))) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) = 1)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > y_2)) (PreH4 : (((Znth i sorted_pages (0 : Int)) - (2 * x_2)) > (0 : Int))) (PreH5 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) > x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (sorted_pages)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : ((0 : Int) <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : ((0 : Int) <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages)) (PreH19 : ( AUXLib.mono_nondec  sorted_pages)) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y i)

noncomputable def solver_entail_wit_3_5 : Prop :=
  (
forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) <= (0 : Int))) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) = 1)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > y_2)) (PreH4 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH5 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (sorted_pages)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : ((0 : Int) <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : ((0 : Int) <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages)) (PreH19 : ( AUXLib.mono_nondec  sorted_pages)) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (intArray.full a n sorted_pages)
|--
  EX sorted_pages_2 : (List Int),
  “ ((0 : Int) <= served) ” &&
  “ (served <= n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y served) ” &&
  “ (Permutation page_counts sorted_pages_2) ”
  &&  (intArray.full a n sorted_pages_2)
) ∨
(
forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) <= (0 : Int))) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) = 1)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > y_2)) (PreH4 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH5 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (sorted_pages)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : ((0 : Int) <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : ((0 : Int) <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages)) (PreH19 : ( AUXLib.mono_nondec  sorted_pages)) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y i) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_5_split_goal_1 : Prop :=
  forall (page_counts : (List Int)) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : ((x_2 - (Z.quot (Znth i sorted_pages (0 : Int)) 2)) <= (0 : Int))) (PreH2 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) = 1)) (PreH3 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > y_2)) (PreH4 : (((Znth i sorted_pages (0 : Int)) - (2 * (Z.quot (Znth i sorted_pages (0 : Int)) 2))) > (0 : Int))) (PreH5 : ((Z.quot (Znth i sorted_pages (0 : Int)) 2) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Int) (sorted_pages)) = n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : ((0 : Int) <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : ((0 : Int) <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages)) (PreH19 : ( AUXLib.mono_nondec  sorted_pages)) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y i)

noncomputable def solver_return_wit_1 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (served : Int) ,
forall (PreH1 : ((0 : Int) <= served)) (PreH2 : (served <= n)) (PreH3 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y served)) (PreH4 : (Permutation page_counts sorted_pages)) ,
  (intArray.full a n sorted_pages)
|--
  EX pages_after : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.Spec  page_counts x y served) ” &&
  “ (Permutation page_counts pages_after) ”
  &&  (intArray.full a n pages_after)

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : (y >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i page_counts (0 : Int))) ∧ ((Znth i page_counts (0 : Int)) <= 10000)))) (PreH6 : (n = ((@Zlength Int) (page_counts)))) ,
  (intArray.full a n page_counts)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (x >= (0 : Int)) ” &&
  “ (y >= (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i page_counts (0 : Int))) ∧ ((Znth i page_counts (0 : Int)) <= 10000))) ” &&
  “ (n = ((@Zlength Int) (page_counts))) ”
  &&  (intArray.full a n page_counts)

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (page_counts : (List Int)) (a : Int) (n : Int) (x : Int) (y : Int) (sorted_pages : (List Int)) (i : Int) (served : Int) (x_2 : Int) (y_2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (sorted_pages)) = n)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= n)) (PreH7 : (served = i)) (PreH8 : ((0 : Int) <= x_2)) (PreH9 : (x_2 <= x)) (PreH10 : ((0 : Int) <= y_2)) (PreH11 : (y_2 <= y)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000)))) (PreH13 : (Permutation page_counts sorted_pages)) (PreH14 : ( AUXLib.mono_nondec  sorted_pages)) (PreH15 : (PrefixResourceState sorted_pages x y i x_2 y_2)) ,
  (intArray.full a n sorted_pages)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (sorted_pages)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (served = i) ” &&
  “ ((0 : Int) <= x_2) ” &&
  “ (x_2 <= x) ” &&
  “ ((0 : Int) <= y_2) ” &&
  “ (y_2 <= y) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_pages (0 : Int))) ∧ ((Znth j sorted_pages (0 : Int)) <= 10000))) ” &&
  “ (Permutation page_counts sorted_pages) ” &&
  “ ( AUXLib.mono_nondec  sorted_pages) ” &&
  “ (PrefixResourceState sorted_pages x y i x_2 y_2) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i sorted_pages (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n sorted_pages)


structure VC_Correct : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1
  proof_of_solver_safety_wit_2 : solver_safety_wit_2
  proof_of_solver_safety_wit_3 : solver_safety_wit_3
  proof_of_solver_safety_wit_4 : solver_safety_wit_4
  proof_of_solver_safety_wit_5 : solver_safety_wit_5
  proof_of_solver_safety_wit_9 : solver_safety_wit_9
  proof_of_solver_safety_wit_12 : solver_safety_wit_12
  proof_of_solver_safety_wit_13 : solver_safety_wit_13
  proof_of_solver_safety_wit_14 : solver_safety_wit_14
  proof_of_solver_safety_wit_15 : solver_safety_wit_15
  proof_of_solver_safety_wit_16 : solver_safety_wit_16
  proof_of_solver_safety_wit_17 : solver_safety_wit_17
  proof_of_solver_safety_wit_18 : solver_safety_wit_18
  proof_of_solver_safety_wit_19 : solver_safety_wit_19
  proof_of_solver_safety_wit_20 : solver_safety_wit_20
  proof_of_solver_safety_wit_21 : solver_safety_wit_21
  proof_of_solver_safety_wit_22 : solver_safety_wit_22
  proof_of_solver_safety_wit_23 : solver_safety_wit_23
  proof_of_solver_safety_wit_24 : solver_safety_wit_24
  proof_of_solver_safety_wit_25 : solver_safety_wit_25
  proof_of_solver_safety_wit_26 : solver_safety_wit_26
  proof_of_solver_safety_wit_27 : solver_safety_wit_27
  proof_of_solver_safety_wit_28 : solver_safety_wit_28
  proof_of_solver_safety_wit_29 : solver_safety_wit_29
  proof_of_solver_safety_wit_30 : solver_safety_wit_30
  proof_of_solver_safety_wit_31 : solver_safety_wit_31
  proof_of_solver_safety_wit_32 : solver_safety_wit_32
  proof_of_solver_safety_wit_33 : solver_safety_wit_33
  proof_of_solver_safety_wit_34 : solver_safety_wit_34
  proof_of_solver_safety_wit_35 : solver_safety_wit_35
  proof_of_solver_safety_wit_36 : solver_safety_wit_36
  proof_of_solver_safety_wit_37 : solver_safety_wit_37
  proof_of_solver_safety_wit_38 : solver_safety_wit_38
  proof_of_solver_safety_wit_39 : solver_safety_wit_39
  proof_of_solver_safety_wit_40 : solver_safety_wit_40
  proof_of_solver_safety_wit_41 : solver_safety_wit_41
  proof_of_solver_safety_wit_42 : solver_safety_wit_42
  proof_of_solver_safety_wit_43 : solver_safety_wit_43
  proof_of_solver_return_wit_1 : solver_return_wit_1
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2
  proof_of_solver_safety_wit_6 : solver_safety_wit_6
  proof_of_solver_safety_wit_7 : solver_safety_wit_7
  proof_of_solver_safety_wit_8 : solver_safety_wit_8
  proof_of_solver_safety_wit_10 : solver_safety_wit_10
  proof_of_solver_safety_wit_11 : solver_safety_wit_11
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2
  proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3
  proof_of_solver_entail_wit_2_4 : solver_entail_wit_2_4
  proof_of_solver_entail_wit_2_5 : solver_entail_wit_2_5
  proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1
  proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2
  proof_of_solver_entail_wit_3_3 : solver_entail_wit_3_3
  proof_of_solver_entail_wit_3_4 : solver_entail_wit_3_4
  proof_of_solver_entail_wit_3_5 : solver_entail_wit_3_5

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_goal
