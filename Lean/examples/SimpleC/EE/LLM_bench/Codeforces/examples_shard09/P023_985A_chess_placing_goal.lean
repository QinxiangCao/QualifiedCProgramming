import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_lib
import AUXLib.MonotonicList

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_lib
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

noncomputable def iabs_safety_wit_1 : Prop :=
  forall (x : Int) ,
forall (PreH1 : (x < (0 : Int))) (PreH2 : ((-100) <= x)) (PreH3 : (x <= 100)) ,
  ((( &( "x" ) )) # Int |-> (x))
|--
  “ (x ≠ (INT_MIN)) ”

noncomputable def iabs_safety_wit_2 : Prop :=
  forall (x : Int) ,
forall (PreH1 : ((-100) <= x)) (PreH2 : (x <= 100)) ,
  ((( &( "x" ) )) # Int |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def iabs_return_wit_1 : Prop :=
  (
forall (x : Int) ,
forall (PreH1 : (x < (0 : Int))) (PreH2 : ((-100) <= x)) (PreH3 : (x <= 100)) ,
  TT && emp 
|--
  “ ((-x) = (Z.abs (x))) ”
  &&  emp
) ∨
(
forall (x : Int) ,
forall (PreH1 : (x < (0 : Int))) (PreH2 : ((-100) <= x)) (PreH3 : (x <= 100)) ,
  TT && emp 
|--
  “ ((-x) = (Z.abs (x))) ”
  &&  emp
)

noncomputable def iabs_return_wit_1_split_goal_1 : Prop :=
  forall (x : Int) ,
forall (PreH1 : (x < (0 : Int))) (PreH2 : ((-100) <= x)) (PreH3 : (x <= 100)) ,
  ((-x) = (Z.abs (x)))

noncomputable def iabs_return_wit_2 : Prop :=
  (
forall (x : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : ((-100) <= x)) (PreH3 : (x <= 100)) ,
  TT && emp 
|--
  “ (x = (Z.abs (x))) ”
  &&  emp
) ∨
(
forall (x : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : ((-100) <= x)) (PreH3 : (x <= 100)) ,
  TT && emp 
|--
  “ (x = (Z.abs (x))) ”
  &&  emp
)

noncomputable def iabs_return_wit_2_split_goal_1 : Prop :=
  forall (x : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : ((-100) <= x)) (PreH3 : (x <= 100)) ,
  (x = (Z.abs (x)))

noncomputable def solver_safety_wit_1 : Prop :=
  forall (positions : (List Int)) (p : Int) (half : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation positions l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < half)) -> ((1 <= (Znth i positions (0 : Int))) ∧ ((Znth i positions (0 : Int)) <= (2 * half))))) (PreH7 : (half = ((@Zlength Int) (positions)))) ,
  ((( &( "even" ) )) # Int64 |->_)
  ** ((( &( "odd" ) )) # Int64 |-> ((0 : Int)))
  ** (intArray.full p half l1)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (positions : (List Int)) (p : Int) (half : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation positions l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < half)) -> ((1 <= (Znth i positions (0 : Int))) ∧ ((Znth i positions (0 : Int)) <= (2 * half))))) (PreH7 : (half = ((@Zlength Int) (positions)))) ,
  ((( &( "odd" ) )) # Int64 |->_)
  ** (intArray.full p half l1)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (positions : (List Int)) (p : Int) (half : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation positions l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < half)) -> ((1 <= (Znth i positions (0 : Int))) ∧ ((Znth i positions (0 : Int)) <= (2 * half))))) (PreH7 : (half = ((@Zlength Int) (positions)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "even" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "odd" ) )) # Int64 |-> ((0 : Int)))
  ** (intArray.full p half l1)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  (
forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH2 : (i < half)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : (half = ((@Zlength Int) (positions)))) (PreH7 : (((@Zlength Int) (sorted)) = half)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH9 : (Permutation positions sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= half)) (PreH13 : ((0 : Int) <= odd)) (PreH14 : (odd <= (100 * i))) (PreH15 : ((0 : Int) <= even)) (PreH16 : (even <= (100 * i))) (PreH17 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "odd" ) )) # Int64 |-> (odd))
  ** ((( &( "even" ) )) # Int64 |-> (even))
|--
  “ ((odd + retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (odd + retval)) ”
) ∨
(
forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH2 : (i < half)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : (half = ((@Zlength Int) (positions)))) (PreH7 : (((@Zlength Int) (sorted)) = half)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH9 : (Permutation positions sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= half)) (PreH13 : ((0 : Int) <= odd)) (PreH14 : (odd <= (100 * i))) (PreH15 : ((0 : Int) <= even)) (PreH16 : (even <= (100 * i))) (PreH17 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "odd" ) )) # Int64 |-> (odd))
  ** ((( &( "even" ) )) # Int64 |-> (even))
|--
  “ ((odd + retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (odd + retval)) ”
)

noncomputable def solver_safety_wit_4_split_goal_1 : Prop :=
  forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH2 : (i < half)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : (half = ((@Zlength Int) (positions)))) (PreH7 : (((@Zlength Int) (sorted)) = half)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH9 : (Permutation positions sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= half)) (PreH13 : ((0 : Int) <= odd)) (PreH14 : (odd <= (100 * i))) (PreH15 : ((0 : Int) <= even)) (PreH16 : (even <= (100 * i))) (PreH17 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "odd" ) )) # Int64 |-> (odd))
  ** ((( &( "even" ) )) # Int64 |-> (even))
|--
  “ ((odd + retval) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_4_split_goal_2 : Prop :=
  forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH2 : (i < half)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : (half = ((@Zlength Int) (positions)))) (PreH7 : (((@Zlength Int) (sorted)) = half)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH9 : (Permutation positions sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= half)) (PreH13 : ((0 : Int) <= odd)) (PreH14 : (odd <= (100 * i))) (PreH15 : ((0 : Int) <= even)) (PreH16 : (even <= (100 * i))) (PreH17 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "odd" ) )) # Int64 |-> (odd))
  ** ((( &( "even" ) )) # Int64 |-> (even))
|--
  “ ((-9223372036854775808) <= (odd + retval)) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) ,
forall (PreH1 : (i < half)) (PreH2 : (2 <= (2 * half))) (PreH3 : ((2 * half) <= 100)) (PreH4 : (Pre (2 * half) positions)) (PreH5 : (half = ((@Zlength Int) (positions)))) (PreH6 : (((@Zlength Int) (sorted)) = half)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH8 : (Permutation positions sorted)) (PreH9 : ( AUXLib.mono_nondec  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= half)) (PreH12 : ((0 : Int) <= odd)) (PreH13 : (odd <= (100 * i))) (PreH14 : ((0 : Int) <= even)) (PreH15 : (even <= (100 * i))) (PreH16 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "odd" ) )) # Int64 |-> (odd))
  ** ((( &( "even" ) )) # Int64 |-> (even))
|--
  “ (((Znth i sorted (0 : Int)) - ((2 * i) + 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i sorted (0 : Int)) - ((2 * i) + 1))) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) ,
forall (PreH1 : (i < half)) (PreH2 : (2 <= (2 * half))) (PreH3 : ((2 * half) <= 100)) (PreH4 : (Pre (2 * half) positions)) (PreH5 : (half = ((@Zlength Int) (positions)))) (PreH6 : (((@Zlength Int) (sorted)) = half)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH8 : (Permutation positions sorted)) (PreH9 : ( AUXLib.mono_nondec  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= half)) (PreH12 : ((0 : Int) <= odd)) (PreH13 : (odd <= (100 * i))) (PreH14 : ((0 : Int) <= even)) (PreH15 : (even <= (100 * i))) (PreH16 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "odd" ) )) # Int64 |-> (odd))
  ** ((( &( "even" ) )) # Int64 |-> (even))
|--
  “ (((2 * i) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * i) + 1)) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) ,
forall (PreH1 : (i < half)) (PreH2 : (2 <= (2 * half))) (PreH3 : ((2 * half) <= 100)) (PreH4 : (Pre (2 * half) positions)) (PreH5 : (half = ((@Zlength Int) (positions)))) (PreH6 : (((@Zlength Int) (sorted)) = half)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH8 : (Permutation positions sorted)) (PreH9 : ( AUXLib.mono_nondec  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= half)) (PreH12 : ((0 : Int) <= odd)) (PreH13 : (odd <= (100 * i))) (PreH14 : ((0 : Int) <= even)) (PreH15 : (even <= (100 * i))) (PreH16 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "odd" ) )) # Int64 |-> (odd))
  ** ((( &( "even" ) )) # Int64 |-> (even))
|--
  “ ((2 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * i)) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) ,
forall (PreH1 : (i < half)) (PreH2 : (2 <= (2 * half))) (PreH3 : ((2 * half) <= 100)) (PreH4 : (Pre (2 * half) positions)) (PreH5 : (half = ((@Zlength Int) (positions)))) (PreH6 : (((@Zlength Int) (sorted)) = half)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH8 : (Permutation positions sorted)) (PreH9 : ( AUXLib.mono_nondec  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= half)) (PreH12 : ((0 : Int) <= odd)) (PreH13 : (odd <= (100 * i))) (PreH14 : ((0 : Int) <= even)) (PreH15 : (even <= (100 * i))) (PreH16 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "odd" ) )) # Int64 |-> (odd))
  ** ((( &( "even" ) )) # Int64 |-> (even))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) ,
forall (PreH1 : (i < half)) (PreH2 : (2 <= (2 * half))) (PreH3 : ((2 * half) <= 100)) (PreH4 : (Pre (2 * half) positions)) (PreH5 : (half = ((@Zlength Int) (positions)))) (PreH6 : (((@Zlength Int) (sorted)) = half)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH8 : (Permutation positions sorted)) (PreH9 : ( AUXLib.mono_nondec  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= half)) (PreH12 : ((0 : Int) <= odd)) (PreH13 : (odd <= (100 * i))) (PreH14 : ((0 : Int) <= even)) (PreH15 : (even <= (100 * i))) (PreH16 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "odd" ) )) # Int64 |-> (odd))
  ** ((( &( "even" ) )) # Int64 |-> (even))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 : Prop :=
  (
forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 2)))))) (PreH2 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half))) (PreH5 : ((2 * half) <= 100)) (PreH6 : (Pre (2 * half) positions)) (PreH7 : (half = ((@Zlength Int) (positions)))) (PreH8 : (((@Zlength Int) (sorted)) = half)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH10 : (Permutation positions sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= half)) (PreH14 : ((0 : Int) <= odd)) (PreH15 : (odd <= (100 * i))) (PreH16 : ((0 : Int) <= even)) (PreH17 : (even <= (100 * i))) (PreH18 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "odd" ) )) # Int64 |-> ((odd + retval)))
  ** ((( &( "even" ) )) # Int64 |-> (even))
|--
  “ ((even + retval_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (even + retval_2)) ”
) ∨
(
forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 2)))))) (PreH2 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half))) (PreH5 : ((2 * half) <= 100)) (PreH6 : (Pre (2 * half) positions)) (PreH7 : (half = ((@Zlength Int) (positions)))) (PreH8 : (((@Zlength Int) (sorted)) = half)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH10 : (Permutation positions sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= half)) (PreH14 : ((0 : Int) <= odd)) (PreH15 : (odd <= (100 * i))) (PreH16 : ((0 : Int) <= even)) (PreH17 : (even <= (100 * i))) (PreH18 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "odd" ) )) # Int64 |-> ((odd + retval)))
  ** ((( &( "even" ) )) # Int64 |-> (even))
|--
  “ ((even + retval_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (even + retval_2)) ”
)

noncomputable def solver_safety_wit_10_split_goal_1 : Prop :=
  forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 2)))))) (PreH2 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half))) (PreH5 : ((2 * half) <= 100)) (PreH6 : (Pre (2 * half) positions)) (PreH7 : (half = ((@Zlength Int) (positions)))) (PreH8 : (((@Zlength Int) (sorted)) = half)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH10 : (Permutation positions sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= half)) (PreH14 : ((0 : Int) <= odd)) (PreH15 : (odd <= (100 * i))) (PreH16 : ((0 : Int) <= even)) (PreH17 : (even <= (100 * i))) (PreH18 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "odd" ) )) # Int64 |-> ((odd + retval)))
  ** ((( &( "even" ) )) # Int64 |-> (even))
|--
  “ ((even + retval_2) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_10_split_goal_2 : Prop :=
  forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 2)))))) (PreH2 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half))) (PreH5 : ((2 * half) <= 100)) (PreH6 : (Pre (2 * half) positions)) (PreH7 : (half = ((@Zlength Int) (positions)))) (PreH8 : (((@Zlength Int) (sorted)) = half)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH10 : (Permutation positions sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= half)) (PreH14 : ((0 : Int) <= odd)) (PreH15 : (odd <= (100 * i))) (PreH16 : ((0 : Int) <= even)) (PreH17 : (even <= (100 * i))) (PreH18 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "odd" ) )) # Int64 |-> ((odd + retval)))
  ** ((( &( "even" ) )) # Int64 |-> (even))
|--
  “ ((-9223372036854775808) <= (even + retval_2)) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH2 : (i < half)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : (half = ((@Zlength Int) (positions)))) (PreH7 : (((@Zlength Int) (sorted)) = half)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH9 : (Permutation positions sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= half)) (PreH13 : ((0 : Int) <= odd)) (PreH14 : (odd <= (100 * i))) (PreH15 : ((0 : Int) <= even)) (PreH16 : (even <= (100 * i))) (PreH17 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "odd" ) )) # Int64 |-> ((odd + retval)))
  ** ((( &( "even" ) )) # Int64 |-> (even))
|--
  “ (((Znth i sorted (0 : Int)) - ((2 * i) + 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i sorted (0 : Int)) - ((2 * i) + 2))) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH2 : (i < half)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : (half = ((@Zlength Int) (positions)))) (PreH7 : (((@Zlength Int) (sorted)) = half)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH9 : (Permutation positions sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= half)) (PreH13 : ((0 : Int) <= odd)) (PreH14 : (odd <= (100 * i))) (PreH15 : ((0 : Int) <= even)) (PreH16 : (even <= (100 * i))) (PreH17 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "odd" ) )) # Int64 |-> ((odd + retval)))
  ** ((( &( "even" ) )) # Int64 |-> (even))
|--
  “ (((2 * i) + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * i) + 2)) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH2 : (i < half)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : (half = ((@Zlength Int) (positions)))) (PreH7 : (((@Zlength Int) (sorted)) = half)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH9 : (Permutation positions sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= half)) (PreH13 : ((0 : Int) <= odd)) (PreH14 : (odd <= (100 * i))) (PreH15 : ((0 : Int) <= even)) (PreH16 : (even <= (100 * i))) (PreH17 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "odd" ) )) # Int64 |-> ((odd + retval)))
  ** ((( &( "even" ) )) # Int64 |-> (even))
|--
  “ ((2 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * i)) ”

noncomputable def solver_safety_wit_14 : Prop :=
  forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH2 : (i < half)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : (half = ((@Zlength Int) (positions)))) (PreH7 : (((@Zlength Int) (sorted)) = half)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH9 : (Permutation positions sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= half)) (PreH13 : ((0 : Int) <= odd)) (PreH14 : (odd <= (100 * i))) (PreH15 : ((0 : Int) <= even)) (PreH16 : (even <= (100 * i))) (PreH17 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "odd" ) )) # Int64 |-> ((odd + retval)))
  ** ((( &( "even" ) )) # Int64 |-> (even))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_15 : Prop :=
  forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH2 : (i < half)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : (half = ((@Zlength Int) (positions)))) (PreH7 : (((@Zlength Int) (sorted)) = half)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH9 : (Permutation positions sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= half)) (PreH13 : ((0 : Int) <= odd)) (PreH14 : (odd <= (100 * i))) (PreH15 : ((0 : Int) <= even)) (PreH16 : (even <= (100 * i))) (PreH17 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "odd" ) )) # Int64 |-> ((odd + retval)))
  ** ((( &( "even" ) )) # Int64 |-> (even))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_16 : Prop :=
  forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 2)))))) (PreH2 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half))) (PreH5 : ((2 * half) <= 100)) (PreH6 : (Pre (2 * half) positions)) (PreH7 : (half = ((@Zlength Int) (positions)))) (PreH8 : (((@Zlength Int) (sorted)) = half)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH10 : (Permutation positions sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= half)) (PreH14 : ((0 : Int) <= odd)) (PreH15 : (odd <= (100 * i))) (PreH16 : ((0 : Int) <= even)) (PreH17 : (even <= (100 * i))) (PreH18 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "odd" ) )) # Int64 |-> ((odd + retval)))
  ** ((( &( "even" ) )) # Int64 |-> ((even + retval_2)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_17 : Prop :=
  forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 2)))))) (PreH2 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half))) (PreH5 : ((2 * half) <= 100)) (PreH6 : (Pre (2 * half) positions)) (PreH7 : (half = ((@Zlength Int) (positions)))) (PreH8 : (((@Zlength Int) (sorted)) = half)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH10 : (Permutation positions sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= half)) (PreH14 : ((0 : Int) <= odd)) (PreH15 : (odd <= (100 * i))) (PreH16 : ((0 : Int) <= even)) (PreH17 : (even <= (100 * i))) (PreH18 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "odd" ) )) # Int64 |-> ((odd + retval)))
  ** ((( &( "even" ) )) # Int64 |-> ((even + retval_2)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (positions : (List Int)) (p : Int) (half : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation positions l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < half)) -> ((1 <= (Znth i positions (0 : Int))) ∧ ((Znth i positions (0 : Int)) <= (2 * half))))) (PreH7 : (half = ((@Zlength Int) (positions)))) ,
  (intArray.full p half l1)
|--
  EX sorted : (List Int),
  “ (2 <= (2 * half)) ” &&
  “ ((2 * half) <= 100) ” &&
  “ (Pre (2 * half) positions) ” &&
  “ (half = ((@Zlength Int) (positions))) ” &&
  “ (((@Zlength Int) (sorted)) = half) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half)))) ” &&
  “ (Permutation positions sorted) ” &&
  “ ( AUXLib.mono_nondec  sorted) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= half) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (100 * (0 : Int))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (100 * (0 : Int))) ” &&
  “ (ChessCostPrefix sorted (0 : Int) (0 : Int) (0 : Int)) ”
  &&  (intArray.full p half sorted)
) ∨
(
forall (positions : (List Int)) (half : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation positions l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < half)) -> ((1 <= (Znth i positions (0 : Int))) ∧ ((Znth i positions (0 : Int)) <= (2 * half))))) (PreH7 : (half = ((@Zlength Int) (positions)))) ,
  TT && emp 
|--
  “ (ChessCostPrefix l1 (0 : Int) (0 : Int) (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) <= (2 * half)))) ” &&
  “ (((@Zlength Int) (l1)) = half) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (positions : (List Int)) (half : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation positions l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < half)) -> ((1 <= (Znth i positions (0 : Int))) ∧ ((Znth i positions (0 : Int)) <= (2 * half))))) (PreH7 : (half = ((@Zlength Int) (positions)))) ,
  (ChessCostPrefix l1 (0 : Int) (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_1_split_goal_2 : Prop :=
  forall (positions : (List Int)) (half : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation positions l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < half)) -> ((1 <= (Znth i positions (0 : Int))) ∧ ((Znth i positions (0 : Int)) <= (2 * half))))) (PreH7 : (half = ((@Zlength Int) (positions)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) <= (2 * half))))

noncomputable def solver_entail_wit_1_split_goal_3 : Prop :=
  forall (positions : (List Int)) (half : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation positions l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < half)) -> ((1 <= (Znth i positions (0 : Int))) ∧ ((Znth i positions (0 : Int)) <= (2 * half))))) (PreH7 : (half = ((@Zlength Int) (positions)))) ,
  (((@Zlength Int) (l1)) = half)

noncomputable def solver_entail_wit_2 : Prop :=
  (
forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 2)))))) (PreH2 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half))) (PreH5 : ((2 * half) <= 100)) (PreH6 : (Pre (2 * half) positions)) (PreH7 : (half = ((@Zlength Int) (positions)))) (PreH8 : (((@Zlength Int) (sorted)) = half)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH10 : (Permutation positions sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= half)) (PreH14 : ((0 : Int) <= odd)) (PreH15 : (odd <= (100 * i))) (PreH16 : ((0 : Int) <= even)) (PreH17 : (even <= (100 * i))) (PreH18 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
|--
  EX sorted_2 : (List Int),
  “ (2 <= (2 * half)) ” &&
  “ ((2 * half) <= 100) ” &&
  “ (Pre (2 * half) positions) ” &&
  “ (half = ((@Zlength Int) (positions))) ” &&
  “ (((@Zlength Int) (sorted_2)) = half) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted_2 (0 : Int))) ∧ ((Znth k sorted_2 (0 : Int)) <= (2 * half)))) ” &&
  “ (Permutation positions sorted_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= half) ” &&
  “ ((0 : Int) <= (odd + retval)) ” &&
  “ ((odd + retval) <= (100 * (i + 1))) ” &&
  “ ((0 : Int) <= (even + retval_2)) ” &&
  “ ((even + retval_2) <= (100 * (i + 1))) ” &&
  “ (ChessCostPrefix sorted_2 (i + 1) (odd + retval) (even + retval_2)) ”
  &&  (intArray.full p half sorted_2)
) ∨
(
forall (positions : (List Int)) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 2)))))) (PreH2 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half))) (PreH5 : ((2 * half) <= 100)) (PreH6 : (Pre (2 * half) positions)) (PreH7 : (half = ((@Zlength Int) (positions)))) (PreH8 : (((@Zlength Int) (sorted)) = half)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH10 : (Permutation positions sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= half)) (PreH14 : ((0 : Int) <= odd)) (PreH15 : (odd <= (100 * i))) (PreH16 : ((0 : Int) <= even)) (PreH17 : (even <= (100 * i))) (PreH18 : (ChessCostPrefix sorted i odd even)) ,
  TT && emp 
|--
  “ (ChessCostPrefix sorted (i + 1) (odd + retval) (even + retval_2)) ” &&
  “ ((even + retval_2) <= (100 * (i + 1))) ” &&
  “ ((0 : Int) <= (even + retval_2)) ” &&
  “ ((odd + retval) <= (100 * (i + 1))) ” &&
  “ ((0 : Int) <= (odd + retval)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 : Prop :=
  forall (positions : (List Int)) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 2)))))) (PreH2 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half))) (PreH5 : ((2 * half) <= 100)) (PreH6 : (Pre (2 * half) positions)) (PreH7 : (half = ((@Zlength Int) (positions)))) (PreH8 : (((@Zlength Int) (sorted)) = half)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH10 : (Permutation positions sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= half)) (PreH14 : ((0 : Int) <= odd)) (PreH15 : (odd <= (100 * i))) (PreH16 : ((0 : Int) <= even)) (PreH17 : (even <= (100 * i))) (PreH18 : (ChessCostPrefix sorted i odd even)) ,
  (ChessCostPrefix sorted (i + 1) (odd + retval) (even + retval_2))

noncomputable def solver_entail_wit_2_split_goal_2 : Prop :=
  forall (positions : (List Int)) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 2)))))) (PreH2 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half))) (PreH5 : ((2 * half) <= 100)) (PreH6 : (Pre (2 * half) positions)) (PreH7 : (half = ((@Zlength Int) (positions)))) (PreH8 : (((@Zlength Int) (sorted)) = half)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH10 : (Permutation positions sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= half)) (PreH14 : ((0 : Int) <= odd)) (PreH15 : (odd <= (100 * i))) (PreH16 : ((0 : Int) <= even)) (PreH17 : (even <= (100 * i))) (PreH18 : (ChessCostPrefix sorted i odd even)) ,
  ((even + retval_2) <= (100 * (i + 1)))

noncomputable def solver_entail_wit_2_split_goal_3 : Prop :=
  forall (positions : (List Int)) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 2)))))) (PreH2 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half))) (PreH5 : ((2 * half) <= 100)) (PreH6 : (Pre (2 * half) positions)) (PreH7 : (half = ((@Zlength Int) (positions)))) (PreH8 : (((@Zlength Int) (sorted)) = half)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH10 : (Permutation positions sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= half)) (PreH14 : ((0 : Int) <= odd)) (PreH15 : (odd <= (100 * i))) (PreH16 : ((0 : Int) <= even)) (PreH17 : (even <= (100 * i))) (PreH18 : (ChessCostPrefix sorted i odd even)) ,
  ((0 : Int) <= (even + retval_2))

noncomputable def solver_entail_wit_2_split_goal_4 : Prop :=
  forall (positions : (List Int)) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 2)))))) (PreH2 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half))) (PreH5 : ((2 * half) <= 100)) (PreH6 : (Pre (2 * half) positions)) (PreH7 : (half = ((@Zlength Int) (positions)))) (PreH8 : (((@Zlength Int) (sorted)) = half)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH10 : (Permutation positions sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= half)) (PreH14 : ((0 : Int) <= odd)) (PreH15 : (odd <= (100 * i))) (PreH16 : ((0 : Int) <= even)) (PreH17 : (even <= (100 * i))) (PreH18 : (ChessCostPrefix sorted i odd even)) ,
  ((odd + retval) <= (100 * (i + 1)))

noncomputable def solver_entail_wit_2_split_goal_5 : Prop :=
  forall (positions : (List Int)) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 2)))))) (PreH2 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half))) (PreH5 : ((2 * half) <= 100)) (PreH6 : (Pre (2 * half) positions)) (PreH7 : (half = ((@Zlength Int) (positions)))) (PreH8 : (((@Zlength Int) (sorted)) = half)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH10 : (Permutation positions sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= half)) (PreH14 : ((0 : Int) <= odd)) (PreH15 : (odd <= (100 * i))) (PreH16 : ((0 : Int) <= even)) (PreH17 : (even <= (100 * i))) (PreH18 : (ChessCostPrefix sorted i odd even)) ,
  ((0 : Int) <= (odd + retval))

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) ,
forall (PreH1 : (odd < even)) (PreH2 : (i >= half)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : (half = ((@Zlength Int) (positions)))) (PreH7 : (((@Zlength Int) (sorted)) = half)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH9 : (Permutation positions sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= half)) (PreH13 : ((0 : Int) <= odd)) (PreH14 : (odd <= (100 * i))) (PreH15 : ((0 : Int) <= even)) (PreH16 : (even <= (100 * i))) (PreH17 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
|--
  EX p_after : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_lib.Spec  (2 * half) positions odd) ” &&
  “ (Permutation positions p_after) ”
  &&  (intArray.full p half p_after)
) ∨
(
forall (positions : (List Int)) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) ,
forall (PreH1 : (odd < even)) (PreH2 : (i >= half)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : (half = ((@Zlength Int) (positions)))) (PreH7 : (((@Zlength Int) (sorted)) = half)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH9 : (Permutation positions sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= half)) (PreH13 : ((0 : Int) <= odd)) (PreH14 : (odd <= (100 * i))) (PreH15 : ((0 : Int) <= even)) (PreH16 : (even <= (100 * i))) (PreH17 : (ChessCostPrefix sorted i odd even)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_lib.Spec  (2 * half) positions odd) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 : Prop :=
  forall (positions : (List Int)) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) ,
forall (PreH1 : (odd < even)) (PreH2 : (i >= half)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : (half = ((@Zlength Int) (positions)))) (PreH7 : (((@Zlength Int) (sorted)) = half)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH9 : (Permutation positions sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= half)) (PreH13 : ((0 : Int) <= odd)) (PreH14 : (odd <= (100 * i))) (PreH15 : ((0 : Int) <= even)) (PreH16 : (even <= (100 * i))) (PreH17 : (ChessCostPrefix sorted i odd even)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_lib.Spec  (2 * half) positions odd)

noncomputable def solver_return_wit_2 : Prop :=
  (
forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) ,
forall (PreH1 : (odd >= even)) (PreH2 : (i >= half)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : (half = ((@Zlength Int) (positions)))) (PreH7 : (((@Zlength Int) (sorted)) = half)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH9 : (Permutation positions sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= half)) (PreH13 : ((0 : Int) <= odd)) (PreH14 : (odd <= (100 * i))) (PreH15 : ((0 : Int) <= even)) (PreH16 : (even <= (100 * i))) (PreH17 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
|--
  EX p_after : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_lib.Spec  (2 * half) positions even) ” &&
  “ (Permutation positions p_after) ”
  &&  (intArray.full p half p_after)
) ∨
(
forall (positions : (List Int)) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) ,
forall (PreH1 : (odd >= even)) (PreH2 : (i >= half)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : (half = ((@Zlength Int) (positions)))) (PreH7 : (((@Zlength Int) (sorted)) = half)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH9 : (Permutation positions sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= half)) (PreH13 : ((0 : Int) <= odd)) (PreH14 : (odd <= (100 * i))) (PreH15 : ((0 : Int) <= even)) (PreH16 : (even <= (100 * i))) (PreH17 : (ChessCostPrefix sorted i odd even)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_lib.Spec  (2 * half) positions even) ”
  &&  emp
)

noncomputable def solver_return_wit_2_split_goal_1 : Prop :=
  forall (positions : (List Int)) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) ,
forall (PreH1 : (odd >= even)) (PreH2 : (i >= half)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : (half = ((@Zlength Int) (positions)))) (PreH7 : (((@Zlength Int) (sorted)) = half)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH9 : (Permutation positions sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= half)) (PreH13 : ((0 : Int) <= odd)) (PreH14 : (odd <= (100 * i))) (PreH15 : ((0 : Int) <= even)) (PreH16 : (even <= (100 * i))) (PreH17 : (ChessCostPrefix sorted i odd even)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_lib.Spec  (2 * half) positions even)

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (positions : (List Int)) (p : Int) (half : Int) ,
forall (PreH1 : (2 <= (2 * half))) (PreH2 : ((2 * half) <= 100)) (PreH3 : (Pre (2 * half) positions)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < half)) -> ((1 <= (Znth i positions (0 : Int))) ∧ ((Znth i positions (0 : Int)) <= (2 * half))))) (PreH5 : (half = ((@Zlength Int) (positions)))) ,
  (intArray.full p half positions)
|--
  “ ((0 : Int) <= half) ” &&
  “ (half <= 50000) ” &&
  “ (2 <= (2 * half)) ” &&
  “ ((2 * half) <= 100) ” &&
  “ (Pre (2 * half) positions) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < half)) -> ((1 <= (Znth i positions (0 : Int))) ∧ ((Znth i positions (0 : Int)) <= (2 * half)))) ” &&
  “ (half = ((@Zlength Int) (positions))) ”
  &&  (intArray.full p half positions)

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) ,
forall (PreH1 : (i < half)) (PreH2 : (2 <= (2 * half))) (PreH3 : ((2 * half) <= 100)) (PreH4 : (Pre (2 * half) positions)) (PreH5 : (half = ((@Zlength Int) (positions)))) (PreH6 : (((@Zlength Int) (sorted)) = half)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH8 : (Permutation positions sorted)) (PreH9 : ( AUXLib.mono_nondec  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= half)) (PreH12 : ((0 : Int) <= odd)) (PreH13 : (odd <= (100 * i))) (PreH14 : ((0 : Int) <= even)) (PreH15 : (even <= (100 * i))) (PreH16 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
|--
  “ (i < half) ” &&
  “ (2 <= (2 * half)) ” &&
  “ ((2 * half) <= 100) ” &&
  “ (Pre (2 * half) positions) ” &&
  “ (half = ((@Zlength Int) (positions))) ” &&
  “ (((@Zlength Int) (sorted)) = half) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half)))) ” &&
  “ (Permutation positions sorted) ” &&
  “ ( AUXLib.mono_nondec  sorted) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= half) ” &&
  “ ((0 : Int) <= odd) ” &&
  “ (odd <= (100 * i)) ” &&
  “ ((0 : Int) <= even) ” &&
  “ (even <= (100 * i)) ” &&
  “ (ChessCostPrefix sorted i odd even) ”
  &&  (((p + (i * sizeof(INT)))) # Int |-> ((Znth i sorted (0 : Int))))
  ** (intArray.missing_i p i (0 : Int) half sorted)

noncomputable def solver_partial_solve_wit_3 : Prop :=
  forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) ,
forall (PreH1 : (i < half)) (PreH2 : (2 <= (2 * half))) (PreH3 : ((2 * half) <= 100)) (PreH4 : (Pre (2 * half) positions)) (PreH5 : (half = ((@Zlength Int) (positions)))) (PreH6 : (((@Zlength Int) (sorted)) = half)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH8 : (Permutation positions sorted)) (PreH9 : ( AUXLib.mono_nondec  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= half)) (PreH12 : ((0 : Int) <= odd)) (PreH13 : (odd <= (100 * i))) (PreH14 : ((0 : Int) <= even)) (PreH15 : (even <= (100 * i))) (PreH16 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
|--
  “ ((-100) <= ((Znth i sorted (0 : Int)) - ((2 * i) + 1))) ” &&
  “ (((Znth i sorted (0 : Int)) - ((2 * i) + 1)) <= 100) ” &&
  “ (i < half) ” &&
  “ (2 <= (2 * half)) ” &&
  “ ((2 * half) <= 100) ” &&
  “ (Pre (2 * half) positions) ” &&
  “ (half = ((@Zlength Int) (positions))) ” &&
  “ (((@Zlength Int) (sorted)) = half) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half)))) ” &&
  “ (Permutation positions sorted) ” &&
  “ ( AUXLib.mono_nondec  sorted) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= half) ” &&
  “ ((0 : Int) <= odd) ” &&
  “ (odd <= (100 * i)) ” &&
  “ ((0 : Int) <= even) ” &&
  “ (even <= (100 * i)) ” &&
  “ (ChessCostPrefix sorted i odd even) ”
  &&  (intArray.full p half sorted)

noncomputable def solver_partial_solve_wit_4 : Prop :=
  forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH2 : (i < half)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : (half = ((@Zlength Int) (positions)))) (PreH7 : (((@Zlength Int) (sorted)) = half)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH9 : (Permutation positions sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= half)) (PreH13 : ((0 : Int) <= odd)) (PreH14 : (odd <= (100 * i))) (PreH15 : ((0 : Int) <= even)) (PreH16 : (even <= (100 * i))) (PreH17 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
|--
  “ (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1))))) ” &&
  “ (i < half) ” &&
  “ (2 <= (2 * half)) ” &&
  “ ((2 * half) <= 100) ” &&
  “ (Pre (2 * half) positions) ” &&
  “ (half = ((@Zlength Int) (positions))) ” &&
  “ (((@Zlength Int) (sorted)) = half) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half)))) ” &&
  “ (Permutation positions sorted) ” &&
  “ ( AUXLib.mono_nondec  sorted) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= half) ” &&
  “ ((0 : Int) <= odd) ” &&
  “ (odd <= (100 * i)) ” &&
  “ ((0 : Int) <= even) ” &&
  “ (even <= (100 * i)) ” &&
  “ (ChessCostPrefix sorted i odd even) ”
  &&  (((p + (i * sizeof(INT)))) # Int |-> ((Znth i sorted (0 : Int))))
  ** (intArray.missing_i p i (0 : Int) half sorted)

noncomputable def solver_partial_solve_wit_5 : Prop :=
  forall (positions : (List Int)) (p : Int) (half : Int) (sorted : (List Int)) (i : Int) (odd : Int) (even : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1)))))) (PreH2 : (i < half)) (PreH3 : (2 <= (2 * half))) (PreH4 : ((2 * half) <= 100)) (PreH5 : (Pre (2 * half) positions)) (PreH6 : (half = ((@Zlength Int) (positions)))) (PreH7 : (((@Zlength Int) (sorted)) = half)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half))))) (PreH9 : (Permutation positions sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= half)) (PreH13 : ((0 : Int) <= odd)) (PreH14 : (odd <= (100 * i))) (PreH15 : ((0 : Int) <= even)) (PreH16 : (even <= (100 * i))) (PreH17 : (ChessCostPrefix sorted i odd even)) ,
  (intArray.full p half sorted)
|--
  “ ((-100) <= ((Znth i sorted (0 : Int)) - ((2 * i) + 2))) ” &&
  “ (((Znth i sorted (0 : Int)) - ((2 * i) + 2)) <= 100) ” &&
  “ (retval = (Z.abs (((Znth i sorted (0 : Int)) - ((2 * i) + 1))))) ” &&
  “ (i < half) ” &&
  “ (2 <= (2 * half)) ” &&
  “ ((2 * half) <= 100) ” &&
  “ (Pre (2 * half) positions) ” &&
  “ (half = ((@Zlength Int) (positions))) ” &&
  “ (((@Zlength Int) (sorted)) = half) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < half)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= (2 * half)))) ” &&
  “ (Permutation positions sorted) ” &&
  “ ( AUXLib.mono_nondec  sorted) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= half) ” &&
  “ ((0 : Int) <= odd) ” &&
  “ (odd <= (100 * i)) ” &&
  “ ((0 : Int) <= even) ” &&
  “ (even <= (100 * i)) ” &&
  “ (ChessCostPrefix sorted i odd even) ”
  &&  (intArray.full p half sorted)


structure VC_Correct : Type where
  proof_of_iabs_safety_wit_1 : iabs_safety_wit_1
  proof_of_iabs_safety_wit_2 : iabs_safety_wit_2
  proof_of_solver_safety_wit_1 : solver_safety_wit_1
  proof_of_solver_safety_wit_2 : solver_safety_wit_2
  proof_of_solver_safety_wit_3 : solver_safety_wit_3
  proof_of_solver_safety_wit_5 : solver_safety_wit_5
  proof_of_solver_safety_wit_6 : solver_safety_wit_6
  proof_of_solver_safety_wit_7 : solver_safety_wit_7
  proof_of_solver_safety_wit_8 : solver_safety_wit_8
  proof_of_solver_safety_wit_9 : solver_safety_wit_9
  proof_of_solver_safety_wit_11 : solver_safety_wit_11
  proof_of_solver_safety_wit_12 : solver_safety_wit_12
  proof_of_solver_safety_wit_13 : solver_safety_wit_13
  proof_of_solver_safety_wit_14 : solver_safety_wit_14
  proof_of_solver_safety_wit_15 : solver_safety_wit_15
  proof_of_solver_safety_wit_16 : solver_safety_wit_16
  proof_of_solver_safety_wit_17 : solver_safety_wit_17
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5
  proof_of_iabs_return_wit_1 : iabs_return_wit_1
  proof_of_iabs_return_wit_2 : iabs_return_wit_2
  proof_of_solver_safety_wit_4 : solver_safety_wit_4
  proof_of_solver_safety_wit_10 : solver_safety_wit_10
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2 : solver_entail_wit_2
  proof_of_solver_return_wit_1 : solver_return_wit_1
  proof_of_solver_return_wit_2 : solver_return_wit_2

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_goal
