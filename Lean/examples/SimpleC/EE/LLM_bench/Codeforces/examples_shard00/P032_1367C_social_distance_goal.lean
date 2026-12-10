import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_lib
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
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (seats)))) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (seats)))) (PreH4 : (((@Zlength Int) (seats)) <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (seats)))) -> (((Znth i seats (0 : Int)) = 48) ∨ ((Znth i seats (0 : Int)) = 49)))) (PreH6 : (Pre k seats)) ,
  ((( &( "last" ) )) # Int |->_)
  ** ((( &( "answer" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (((-k) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((-k) - 1)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (seats)))) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (seats)))) (PreH4 : (((@Zlength Int) (seats)) <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (seats)))) -> (((Znth i seats (0 : Int)) = 48) ∨ ((Znth i seats (0 : Int)) = 49)))) (PreH6 : (Pre k seats)) ,
  ((( &( "last" ) )) # Int |->_)
  ** ((( &( "answer" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (k ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (seats)))) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (seats)))) (PreH4 : (((@Zlength Int) (seats)) <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (seats)))) -> (((Znth i seats (0 : Int)) = 48) ∨ ((Znth i seats (0 : Int)) = 49)))) (PreH6 : (Pre k seats)) ,
  ((( &( "last" ) )) # Int |->_)
  ** ((( &( "answer" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (seats)))) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (seats)))) (PreH4 : (((@Zlength Int) (seats)) <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (seats)))) -> (((Znth i seats (0 : Int)) = 48) ∨ ((Znth i seats (0 : Int)) = 49)))) (PreH6 : (Pre k seats)) ,
  ((( &( "answer" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (seats)))) (PreH5 : (((@Zlength Int) (seats)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (seats)))) -> (((Znth i seats (0 : Int)) = 48) ∨ ((Znth i seats (0 : Int)) = 49)))) (PreH7 : (Pre k seats)) ,
  ((( &( "nearest" ) )) # Int |->_)
  ** (intArray.undef_full retval n)
  ** ((( &( "next" ) )) # Ptr |-> (retval))
  ** ((( &( "last" ) )) # Int |-> (((-k) - 1)))
  ** ((( &( "answer" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((n + k) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + k)) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (seats)))) (PreH5 : (((@Zlength Int) (seats)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (seats)))) -> (((Znth i seats (0 : Int)) = 48) ∨ ((Znth i seats (0 : Int)) = 49)))) (PreH7 : (Pre k seats)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "nearest" ) )) # Int |-> ((n + k)))
  ** (intArray.undef_full retval n)
  ** ((( &( "next" ) )) # Ptr |-> (retval))
  ** ((( &( "last" ) )) # Int |-> (((-k) - 1)))
  ** ((( &( "answer" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (seats)))) (PreH5 : (((@Zlength Int) (seats)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (seats)))) -> (((Znth i seats (0 : Int)) = 48) ∨ ((Znth i seats (0 : Int)) = 49)))) (PreH7 : (Pre k seats)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "nearest" ) )) # Int |-> ((n + k)))
  ** (intArray.undef_full retval n)
  ** ((( &( "next" ) )) # Ptr |-> (retval))
  ** ((( &( "last" ) )) # Int |-> (((-k) - 1)))
  ** ((( &( "answer" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (suffix : (List Int)) (answer : Int) (last : Int) (i : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (seats)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH6 : (Pre k seats)) (PreH7 : (answer = (0 : Int))) (PreH8 : (last = ((-k) - 1))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((i + 1) <= nearest)) (PreH12 : (nearest <= (n + k))) (PreH13 : (RightNearest seats k (i + 1) nearest)) (PreH14 : (RightNearestSuffix seats k (i + 1) suffix)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nearest" ) )) # Int |-> (nearest))
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** (intArray.undef_seg next (0 : Int) (i + 1))
  ** (intArray.seg next (i + 1) n suffix)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (suffix : (List Int)) (answer : Int) (last : Int) (i : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (n = ((@Zlength Int) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH7 : (Pre k seats)) (PreH8 : (answer = (0 : Int))) (PreH9 : (last = ((-k) - 1))) (PreH10 : ((-1) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= nearest)) (PreH13 : (nearest <= (n + k))) (PreH14 : (RightNearest seats k (i + 1) nearest)) (PreH15 : (RightNearestSuffix seats k (i + 1) suffix)) ,
  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nearest" ) )) # Int |-> (nearest))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** (intArray.undef_seg next (0 : Int) (i + 1))
  ** (intArray.seg next (i + 1) n suffix)
|--
  “ (49 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 49) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (suffix : (List Int)) (answer : Int) (last : Int) (i : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (i >= (0 : Int))) (PreH3 : (n = ((@Zlength Int) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH8 : (Pre k seats)) (PreH9 : (answer = (0 : Int))) (PreH10 : (last = ((-k) - 1))) (PreH11 : ((-1) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= nearest)) (PreH14 : (nearest <= (n + k))) (PreH15 : (RightNearest seats k (i + 1) nearest)) (PreH16 : (RightNearestSuffix seats k (i + 1) suffix)) ,
  (intArray.undef_seg next (0 : Int) i)
  ** (((next + (i * sizeof(INT)))) # Int |-> (i))
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nearest" ) )) # Int |-> (i))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** (intArray.seg next (i + 1) n suffix)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (suffix : (List Int)) (answer : Int) (last : Int) (i : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (i >= (0 : Int))) (PreH3 : (n = ((@Zlength Int) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH8 : (Pre k seats)) (PreH9 : (answer = (0 : Int))) (PreH10 : (last = ((-k) - 1))) (PreH11 : ((-1) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= nearest)) (PreH14 : (nearest <= (n + k))) (PreH15 : (RightNearest seats k (i + 1) nearest)) (PreH16 : (RightNearestSuffix seats k (i + 1) suffix)) ,
  (intArray.undef_seg next (0 : Int) i)
  ** (((next + (i * sizeof(INT)))) # Int |-> (i))
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nearest" ) )) # Int |-> (i))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** (intArray.seg next (i + 1) n suffix)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (suffix : (List Int)) (answer : Int) (last : Int) (i : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (i >= (0 : Int))) (PreH3 : (n = ((@Zlength Int) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH8 : (Pre k seats)) (PreH9 : (answer = (0 : Int))) (PreH10 : (last = ((-k) - 1))) (PreH11 : ((-1) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= nearest)) (PreH14 : (nearest <= (n + k))) (PreH15 : (RightNearest seats k (i + 1) nearest)) (PreH16 : (RightNearestSuffix seats k (i + 1) suffix)) ,
  (intArray.undef_seg next (0 : Int) i)
  ** (((next + (i * sizeof(INT)))) # Int |-> (nearest))
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nearest" ) )) # Int |-> (nearest))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** (intArray.seg next (i + 1) n suffix)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (suffix : (List Int)) (answer : Int) (last : Int) (i : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (i >= (0 : Int))) (PreH3 : (n = ((@Zlength Int) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH8 : (Pre k seats)) (PreH9 : (answer = (0 : Int))) (PreH10 : (last = ((-k) - 1))) (PreH11 : ((-1) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= nearest)) (PreH14 : (nearest <= (n + k))) (PreH15 : (RightNearest seats k (i + 1) nearest)) (PreH16 : (RightNearestSuffix seats k (i + 1) suffix)) ,
  (intArray.undef_seg next (0 : Int) i)
  ** (((next + (i * sizeof(INT)))) # Int |-> (nearest))
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nearest" ) )) # Int |-> (nearest))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** (intArray.seg next (i + 1) n suffix)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (seats)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH6 : (Pre k seats)) (PreH7 : (answer = (0 : Int))) (PreH8 : (last = ((-k) - 1))) (PreH9 : ((0 : Int) <= nearest)) (PreH10 : (nearest <= (n + k))) (PreH11 : (RightNearest seats k (0 : Int) nearest)) (PreH12 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "nearest" ) )) # Int |-> (nearest))
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** (intArray.full next n next_values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_15 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH7 : (Pre k seats)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= i)) (PreH12 : (((-k) - 1) <= last)) (PreH13 : (last < i)) (PreH14 : ((0 : Int) <= nearest)) (PreH15 : (nearest <= (n + k))) (PreH16 : (RightNearest seats k (0 : Int) nearest)) (PreH17 : (PrefixPlacementState seats k i last answer)) (PreH18 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "nearest" ) )) # Int |-> (nearest))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** (intArray.full next n next_values)
|--
  “ (49 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 49) ”

noncomputable def solver_safety_wit_16 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH8 : (Pre k seats)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((-k) - 1) <= last)) (PreH14 : (last < i)) (PreH15 : ((0 : Int) <= nearest)) (PreH16 : (nearest <= (n + k))) (PreH17 : (RightNearest seats k (0 : Int) nearest)) (PreH18 : (PrefixPlacementState seats k i last answer)) (PreH19 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "nearest" ) )) # Int |-> (nearest))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** (intArray.full next n next_values)
|--
  “ ((i - last) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - last)) ”

noncomputable def solver_safety_wit_17 : Prop :=
  (
forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((i - last) > k)) (PreH2 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (seats)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH9 : (Pre k seats)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((-k) - 1) <= last)) (PreH15 : (last < i)) (PreH16 : ((0 : Int) <= nearest)) (PreH17 : (nearest <= (n + k))) (PreH18 : (RightNearest seats k (0 : Int) nearest)) (PreH19 : (PrefixPlacementState seats k i last answer)) (PreH20 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (intArray.full next n next_values)
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "nearest" ) )) # Int |-> (nearest))
  ** ((( &( "next" ) )) # Ptr |-> (next))
|--
  “ (((Znth i next_values (0 : Int)) - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i next_values (0 : Int)) - i)) ”
) ∨
(
forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((i - last) > k)) (PreH2 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (seats)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH9 : (Pre k seats)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((-k) - 1) <= last)) (PreH15 : (last < i)) (PreH16 : ((0 : Int) <= nearest)) (PreH17 : (nearest <= (n + k))) (PreH18 : (RightNearest seats k (0 : Int) nearest)) (PreH19 : (PrefixPlacementState seats k i last answer)) (PreH20 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (intArray.full next n next_values)
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "nearest" ) )) # Int |-> (nearest))
  ** ((( &( "next" ) )) # Ptr |-> (next))
|--
  “ (((Znth i next_values (0 : Int)) - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i next_values (0 : Int)) - i)) ”
)

noncomputable def solver_safety_wit_17_split_goal_1 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((i - last) > k)) (PreH2 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (seats)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH9 : (Pre k seats)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((-k) - 1) <= last)) (PreH15 : (last < i)) (PreH16 : ((0 : Int) <= nearest)) (PreH17 : (nearest <= (n + k))) (PreH18 : (RightNearest seats k (0 : Int) nearest)) (PreH19 : (PrefixPlacementState seats k i last answer)) (PreH20 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (intArray.full next n next_values)
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "nearest" ) )) # Int |-> (nearest))
  ** ((( &( "next" ) )) # Ptr |-> (next))
|--
  “ (((Znth i next_values (0 : Int)) - i) <= INT_MAX) ”

noncomputable def solver_safety_wit_17_split_goal_2 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((i - last) > k)) (PreH2 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (seats)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH9 : (Pre k seats)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((-k) - 1) <= last)) (PreH15 : (last < i)) (PreH16 : ((0 : Int) <= nearest)) (PreH17 : (nearest <= (n + k))) (PreH18 : (RightNearest seats k (0 : Int) nearest)) (PreH19 : (PrefixPlacementState seats k i last answer)) (PreH20 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (intArray.full next n next_values)
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "nearest" ) )) # Int |-> (nearest))
  ** ((( &( "next" ) )) # Ptr |-> (next))
|--
  “ ((INT_MIN) <= ((Znth i next_values (0 : Int)) - i)) ”

noncomputable def solver_safety_wit_18 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (((Znth i next_values (0 : Int)) - i) > k)) (PreH2 : ((i - last) > k)) (PreH3 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH10 : (Pre k seats)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1) <= last)) (PreH16 : (last < i)) (PreH17 : ((0 : Int) <= nearest)) (PreH18 : (nearest <= (n + k))) (PreH19 : (RightNearest seats k (0 : Int) nearest)) (PreH20 : (PrefixPlacementState seats k i last answer)) (PreH21 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (intArray.full next n next_values)
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "nearest" ) )) # Int |-> (nearest))
  ** ((( &( "next" ) )) # Ptr |-> (next))
|--
  “ ((answer + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (answer + 1)) ”

noncomputable def solver_safety_wit_19 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (((Znth i next_values (0 : Int)) - i) > k)) (PreH2 : ((i - last) > k)) (PreH3 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH10 : (Pre k seats)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1) <= last)) (PreH16 : (last < i)) (PreH17 : ((0 : Int) <= nearest)) (PreH18 : (nearest <= (n + k))) (PreH19 : (RightNearest seats k (0 : Int) nearest)) (PreH20 : (PrefixPlacementState seats k i last answer)) (PreH21 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (intArray.full next n next_values)
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "nearest" ) )) # Int |-> (nearest))
  ** ((( &( "next" ) )) # Ptr |-> (next))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (((Znth i next_values (0 : Int)) - i) > k)) (PreH2 : ((i - last) > k)) (PreH3 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH10 : (Pre k seats)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1) <= last)) (PreH16 : (last < i)) (PreH17 : ((0 : Int) <= nearest)) (PreH18 : (nearest <= (n + k))) (PreH19 : (RightNearest seats k (0 : Int) nearest)) (PreH20 : (PrefixPlacementState seats k i last answer)) (PreH21 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (intArray.full next n next_values)
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((answer + 1)))
  ** ((( &( "last" ) )) # Int |-> (i))
  ** ((( &( "nearest" ) )) # Int |-> (nearest))
  ** ((( &( "next" ) )) # Ptr |-> (next))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_21 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (((Znth i next_values (0 : Int)) - i) > k)) (PreH2 : ((i - last) > k)) (PreH3 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH10 : (Pre k seats)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1) <= last)) (PreH16 : (last < i)) (PreH17 : ((0 : Int) <= nearest)) (PreH18 : (nearest <= (n + k))) (PreH19 : (RightNearest seats k (0 : Int) nearest)) (PreH20 : (PrefixPlacementState seats k i last answer)) (PreH21 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (intArray.full next n next_values)
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((answer + 1)))
  ** ((( &( "last" ) )) # Int |-> (i))
  ** ((( &( "nearest" ) )) # Int |-> (nearest))
  ** ((( &( "next" ) )) # Ptr |-> (next))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((i - last) <= k)) (PreH2 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (seats)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH9 : (Pre k seats)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((-k) - 1) <= last)) (PreH15 : (last < i)) (PreH16 : ((0 : Int) <= nearest)) (PreH17 : (nearest <= (n + k))) (PreH18 : (RightNearest seats k (0 : Int) nearest)) (PreH19 : (PrefixPlacementState seats k i last answer)) (PreH20 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "nearest" ) )) # Int |-> (nearest))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** (intArray.full next n next_values)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_23 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((i - last) <= k)) (PreH2 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (seats)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH9 : (Pre k seats)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((-k) - 1) <= last)) (PreH15 : (last < i)) (PreH16 : ((0 : Int) <= nearest)) (PreH17 : (nearest <= (n + k))) (PreH18 : (RightNearest seats k (0 : Int) nearest)) (PreH19 : (PrefixPlacementState seats k i last answer)) (PreH20 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "nearest" ) )) # Int |-> (nearest))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** (intArray.full next n next_values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (((Znth i next_values (0 : Int)) - i) <= k)) (PreH2 : ((i - last) > k)) (PreH3 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH10 : (Pre k seats)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1) <= last)) (PreH16 : (last < i)) (PreH17 : ((0 : Int) <= nearest)) (PreH18 : (nearest <= (n + k))) (PreH19 : (RightNearest seats k (0 : Int) nearest)) (PreH20 : (PrefixPlacementState seats k i last answer)) (PreH21 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (intArray.full next n next_values)
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "nearest" ) )) # Int |-> (nearest))
  ** ((( &( "next" ) )) # Ptr |-> (next))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_25 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (((Znth i next_values (0 : Int)) - i) <= k)) (PreH2 : ((i - last) > k)) (PreH3 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH10 : (Pre k seats)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1) <= last)) (PreH16 : (last < i)) (PreH17 : ((0 : Int) <= nearest)) (PreH18 : (nearest <= (n + k))) (PreH19 : (RightNearest seats k (0 : Int) nearest)) (PreH20 : (PrefixPlacementState seats k i last answer)) (PreH21 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (intArray.full next n next_values)
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "nearest" ) )) # Int |-> (nearest))
  ** ((( &( "next" ) )) # Ptr |-> (next))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_26 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH8 : (Pre k seats)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((-k) - 1) <= last)) (PreH14 : (last < i)) (PreH15 : ((0 : Int) <= nearest)) (PreH16 : (nearest <= (n + k))) (PreH17 : (RightNearest seats k (0 : Int) nearest)) (PreH18 : (PrefixPlacementState seats k i last answer)) (PreH19 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "last" ) )) # Int |-> (i))
  ** ((( &( "nearest" ) )) # Int |-> (nearest))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** (intArray.full next n next_values)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_27 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH8 : (Pre k seats)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((-k) - 1) <= last)) (PreH14 : (last < i)) (PreH15 : ((0 : Int) <= nearest)) (PreH16 : (nearest <= (n + k))) (PreH17 : (RightNearest seats k (0 : Int) nearest)) (PreH18 : (PrefixPlacementState seats k i last answer)) (PreH19 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "last" ) )) # Int |-> (i))
  ** ((( &( "nearest" ) )) # Int |-> (nearest))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** (intArray.full next n next_values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (seats)))) (PreH5 : (((@Zlength Int) (seats)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (seats)))) -> (((Znth i seats (0 : Int)) = 48) ∨ ((Znth i seats (0 : Int)) = 49)))) (PreH7 : (Pre k seats)) ,
  (intArray.undef_full retval n)
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX suffix : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (((-k) - 1) = ((-k) - 1)) ” &&
  “ ((-1) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ (((n - 1) + 1) <= (n + k)) ” &&
  “ ((n + k) <= (n + k)) ” &&
  “ (RightNearest seats k ((n - 1) + 1) (n + k)) ” &&
  “ (RightNearestSuffix seats k ((n - 1) + 1) suffix) ”
  &&  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg retval (0 : Int) ((n - 1) + 1))
  ** (intArray.seg retval ((n - 1) + 1) n suffix)
) ∨
(
forall (seats : (List Int)) (n : Int) (k : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= ((@Zlength Int) (seats)))) (PreH5 : (((@Zlength Int) (seats)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (seats)))) -> (((Znth i seats (0 : Int)) = 48) ∨ ((Znth i seats (0 : Int)) = 49)))) (PreH7 : (Pre k seats)) ,
  (intArray.undef_full retval n)
|--
  EX suffix : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ ((-1) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ (((n - 1) + 1) <= (n + k)) ” &&
  “ ((n + k) <= (n + k)) ” &&
  “ (RightNearest seats k ((n - 1) + 1) (n + k)) ” &&
  “ (RightNearestSuffix seats k ((n - 1) + 1) suffix) ”
  &&  (intArray.undef_seg retval (0 : Int) ((n - 1) + 1))
  ** (intArray.seg retval ((n - 1) + 1) n suffix)
)

noncomputable def solver_entail_wit_2_1 : Prop :=
  (
forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (suffix : (List Int)) (answer : Int) (last : Int) (i : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (i >= (0 : Int))) (PreH3 : (n = ((@Zlength Int) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH8 : (Pre k seats)) (PreH9 : (answer = (0 : Int))) (PreH10 : (last = ((-k) - 1))) (PreH11 : ((-1) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= nearest)) (PreH14 : (nearest <= (n + k))) (PreH15 : (RightNearest seats k (i + 1) nearest)) (PreH16 : (RightNearestSuffix seats k (i + 1) suffix)) ,
  (intArray.undef_seg next (0 : Int) i)
  ** (((next + (i * sizeof(INT)))) # Int |-> (i))
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.seg next (i + 1) n suffix)
|--
  EX suffix_2 : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (last = ((-k) - 1)) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ (((i - 1) + 1) <= i) ” &&
  “ (i <= (n + k)) ” &&
  “ (RightNearest seats k ((i - 1) + 1) i) ” &&
  “ (RightNearestSuffix seats k ((i - 1) + 1) suffix_2) ”
  &&  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg next (0 : Int) ((i - 1) + 1))
  ** (intArray.seg next ((i - 1) + 1) n suffix_2)
) ∨
(
forall (seats : (List Int)) (n : Int) (k : Int) (suffix : (List Int)) (answer : Int) (last : Int) (i : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : (i >= (0 : Int))) (PreH5 : (n = ((@Zlength Int) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH10 : (Pre k seats)) (PreH11 : (answer = (0 : Int))) (PreH12 : (last = ((-k) - 1))) (PreH13 : ((-1) <= i)) (PreH14 : (i < n)) (PreH15 : ((i + 1) <= nearest)) (PreH16 : (nearest <= (n + k))) (PreH17 : (RightNearest seats k (i + 1) nearest)) (PreH18 : (RightNearestSuffix seats k (i + 1) suffix)) ,
  (((next + (i * sizeof(INT)))) # Int |-> (i))
  ** (intArray.seg next (i + 1) n suffix)
|--
  EX suffix_2 : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (last = ((-k) - 1)) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ (((i - 1) + 1) <= i) ” &&
  “ (i <= (n + k)) ” &&
  “ (RightNearest seats k ((i - 1) + 1) i) ” &&
  “ (RightNearestSuffix seats k ((i - 1) + 1) suffix_2) ”
  &&  (intArray.seg next ((i - 1) + 1) n suffix_2)
)

noncomputable def solver_entail_wit_2_2 : Prop :=
  (
forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (suffix : (List Int)) (answer : Int) (last : Int) (i : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (i >= (0 : Int))) (PreH3 : (n = ((@Zlength Int) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH8 : (Pre k seats)) (PreH9 : (answer = (0 : Int))) (PreH10 : (last = ((-k) - 1))) (PreH11 : ((-1) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= nearest)) (PreH14 : (nearest <= (n + k))) (PreH15 : (RightNearest seats k (i + 1) nearest)) (PreH16 : (RightNearestSuffix seats k (i + 1) suffix)) ,
  (intArray.undef_seg next (0 : Int) i)
  ** (((next + (i * sizeof(INT)))) # Int |-> (nearest))
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.seg next (i + 1) n suffix)
|--
  EX suffix_2 : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (last = ((-k) - 1)) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ (((i - 1) + 1) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k ((i - 1) + 1) nearest) ” &&
  “ (RightNearestSuffix seats k ((i - 1) + 1) suffix_2) ”
  &&  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg next (0 : Int) ((i - 1) + 1))
  ** (intArray.seg next ((i - 1) + 1) n suffix_2)
) ∨
(
forall (seats : (List Int)) (n : Int) (k : Int) (suffix : (List Int)) (answer : Int) (last : Int) (i : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (nearest <= INT_MAX)) (PreH2 : (nearest >= INT_MIN)) (PreH3 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : (i >= (0 : Int))) (PreH5 : (n = ((@Zlength Int) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH10 : (Pre k seats)) (PreH11 : (answer = (0 : Int))) (PreH12 : (last = ((-k) - 1))) (PreH13 : ((-1) <= i)) (PreH14 : (i < n)) (PreH15 : ((i + 1) <= nearest)) (PreH16 : (nearest <= (n + k))) (PreH17 : (RightNearest seats k (i + 1) nearest)) (PreH18 : (RightNearestSuffix seats k (i + 1) suffix)) ,
  (((next + (i * sizeof(INT)))) # Int |-> (nearest))
  ** (intArray.seg next (i + 1) n suffix)
|--
  EX suffix_2 : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (last = ((-k) - 1)) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ (((i - 1) + 1) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k ((i - 1) + 1) nearest) ” &&
  “ (RightNearestSuffix seats k ((i - 1) + 1) suffix_2) ”
  &&  (intArray.seg next ((i - 1) + 1) n suffix_2)
)

noncomputable def solver_entail_wit_3 : Prop :=
  (
forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (suffix : (List Int)) (answer : Int) (last : Int) (i : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (n = ((@Zlength Int) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH7 : (Pre k seats)) (PreH8 : (answer = (0 : Int))) (PreH9 : (last = ((-k) - 1))) (PreH10 : ((-1) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= nearest)) (PreH13 : (nearest <= (n + k))) (PreH14 : (RightNearest seats k (i + 1) nearest)) (PreH15 : (RightNearestSuffix seats k (i + 1) suffix)) ,
  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg next (0 : Int) (i + 1))
  ** (intArray.seg next (i + 1) n suffix)
|--
  EX next_values : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (last = ((-k) - 1)) ” &&
  “ ((0 : Int) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k (0 : Int) nearest) ” &&
  “ (RightNearestSuffix seats k (0 : Int) next_values) ”
  &&  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full next n next_values)
) ∨
(
forall (seats : (List Int)) (n : Int) (k : Int) (suffix : (List Int)) (answer : Int) (last : Int) (i : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (n = ((@Zlength Int) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH7 : (Pre k seats)) (PreH8 : (answer = (0 : Int))) (PreH9 : (last = ((-k) - 1))) (PreH10 : ((-1) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= nearest)) (PreH13 : (nearest <= (n + k))) (PreH14 : (RightNearest seats k (i + 1) nearest)) (PreH15 : (RightNearestSuffix seats k (i + 1) suffix)) ,
  (intArray.seg next (i + 1) n suffix)
|--
  EX next_values : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (last = ((-k) - 1)) ” &&
  “ ((0 : Int) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k (0 : Int) nearest) ” &&
  “ (RightNearestSuffix seats k (0 : Int) next_values) ”
  &&  (intArray.full next n next_values)
)

noncomputable def solver_entail_wit_4 : Prop :=
  (
forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (seats)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH6 : (Pre k seats)) (PreH7 : (answer = (0 : Int))) (PreH8 : (last = ((-k) - 1))) (PreH9 : ((0 : Int) <= nearest)) (PreH10 : (nearest <= (n + k))) (PreH11 : (RightNearest seats k (0 : Int) nearest)) (PreH12 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full next n next_values)
|--
  EX next_values_2 : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (0 : Int)) ” &&
  “ (((-k) - 1) <= last) ” &&
  “ (last < (0 : Int)) ” &&
  “ ((0 : Int) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k (0 : Int) nearest) ” &&
  “ (PrefixPlacementState seats k (0 : Int) last answer) ” &&
  “ (RightNearestSuffix seats k (0 : Int) next_values_2) ”
  &&  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full next n next_values_2)
) ∨
(
forall (seats : (List Int)) (n : Int) (k : Int) (next_values : (List Int)) (answer : Int) (last : Int) (nearest : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (seats)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH6 : (Pre k seats)) (PreH7 : (answer = (0 : Int))) (PreH8 : (last = ((-k) - 1))) (PreH9 : ((0 : Int) <= nearest)) (PreH10 : (nearest <= (n + k))) (PreH11 : (RightNearest seats k (0 : Int) nearest)) (PreH12 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  TT && emp 
|--
  “ (PrefixPlacementState seats k (0 : Int) ((-k) - 1) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 : Prop :=
  forall (seats : (List Int)) (n : Int) (k : Int) (next_values : (List Int)) (answer : Int) (last : Int) (nearest : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (seats)))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH6 : (Pre k seats)) (PreH7 : (answer = (0 : Int))) (PreH8 : (last = ((-k) - 1))) (PreH9 : ((0 : Int) <= nearest)) (PreH10 : (nearest <= (n + k))) (PreH11 : (RightNearest seats k (0 : Int) nearest)) (PreH12 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (PrefixPlacementState seats k (0 : Int) ((-k) - 1) (0 : Int))

noncomputable def solver_entail_wit_5_1 : Prop :=
  (
forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (((Znth i next_values (0 : Int)) - i) > k)) (PreH2 : ((i - last) > k)) (PreH3 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH10 : (Pre k seats)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1) <= last)) (PreH16 : (last < i)) (PreH17 : ((0 : Int) <= nearest)) (PreH18 : (nearest <= (n + k))) (PreH19 : (RightNearest seats k (0 : Int) nearest)) (PreH20 : (PrefixPlacementState seats k i last answer)) (PreH21 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (intArray.full next n next_values)
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX next_values_2 : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (answer + 1)) ” &&
  “ ((answer + 1) <= (i + 1)) ” &&
  “ (((-k) - 1) <= i) ” &&
  “ (i < (i + 1)) ” &&
  “ ((0 : Int) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k (0 : Int) nearest) ” &&
  “ (PrefixPlacementState seats k (i + 1) i (answer + 1)) ” &&
  “ (RightNearestSuffix seats k (0 : Int) next_values_2) ”
  &&  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full next n next_values_2)
) ∨
(
forall (seats : (List Int)) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) ,
forall (PreH1 : (((Znth i next_values (0 : Int)) - i) > k)) (PreH2 : ((i - last) > k)) (PreH3 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH10 : (Pre k seats)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1) <= last)) (PreH16 : (last < i)) (PreH17 : ((0 : Int) <= nearest)) (PreH18 : (nearest <= (n + k))) (PreH19 : (RightNearest seats k (0 : Int) nearest)) (PreH20 : (PrefixPlacementState seats k i last answer)) (PreH21 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  TT && emp 
|--
  “ (PrefixPlacementState seats k (i + 1) i (answer + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_1_split_goal_1 : Prop :=
  forall (seats : (List Int)) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) ,
forall (PreH1 : (((Znth i next_values (0 : Int)) - i) > k)) (PreH2 : ((i - last) > k)) (PreH3 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH10 : (Pre k seats)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1) <= last)) (PreH16 : (last < i)) (PreH17 : ((0 : Int) <= nearest)) (PreH18 : (nearest <= (n + k))) (PreH19 : (RightNearest seats k (0 : Int) nearest)) (PreH20 : (PrefixPlacementState seats k i last answer)) (PreH21 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (PrefixPlacementState seats k (i + 1) i (answer + 1))

noncomputable def solver_entail_wit_5_2 : Prop :=
  (
forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((i - last) <= k)) (PreH2 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (seats)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH9 : (Pre k seats)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((-k) - 1) <= last)) (PreH15 : (last < i)) (PreH16 : ((0 : Int) <= nearest)) (PreH17 : (nearest <= (n + k))) (PreH18 : (RightNearest seats k (0 : Int) nearest)) (PreH19 : (PrefixPlacementState seats k i last answer)) (PreH20 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full next n next_values)
|--
  EX next_values_2 : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (i + 1)) ” &&
  “ (((-k) - 1) <= last) ” &&
  “ (last < (i + 1)) ” &&
  “ ((0 : Int) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k (0 : Int) nearest) ” &&
  “ (PrefixPlacementState seats k (i + 1) last answer) ” &&
  “ (RightNearestSuffix seats k (0 : Int) next_values_2) ”
  &&  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full next n next_values_2)
) ∨
(
forall (seats : (List Int)) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) ,
forall (PreH1 : ((i - last) <= k)) (PreH2 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (seats)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH9 : (Pre k seats)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((-k) - 1) <= last)) (PreH15 : (last < i)) (PreH16 : ((0 : Int) <= nearest)) (PreH17 : (nearest <= (n + k))) (PreH18 : (RightNearest seats k (0 : Int) nearest)) (PreH19 : (PrefixPlacementState seats k i last answer)) (PreH20 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  TT && emp 
|--
  “ (PrefixPlacementState seats k (i + 1) last answer) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_2_split_goal_1 : Prop :=
  forall (seats : (List Int)) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) ,
forall (PreH1 : ((i - last) <= k)) (PreH2 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (seats)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH9 : (Pre k seats)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((-k) - 1) <= last)) (PreH15 : (last < i)) (PreH16 : ((0 : Int) <= nearest)) (PreH17 : (nearest <= (n + k))) (PreH18 : (RightNearest seats k (0 : Int) nearest)) (PreH19 : (PrefixPlacementState seats k i last answer)) (PreH20 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (PrefixPlacementState seats k (i + 1) last answer)

noncomputable def solver_entail_wit_5_3 : Prop :=
  (
forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (((Znth i next_values (0 : Int)) - i) <= k)) (PreH2 : ((i - last) > k)) (PreH3 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH10 : (Pre k seats)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1) <= last)) (PreH16 : (last < i)) (PreH17 : ((0 : Int) <= nearest)) (PreH18 : (nearest <= (n + k))) (PreH19 : (RightNearest seats k (0 : Int) nearest)) (PreH20 : (PrefixPlacementState seats k i last answer)) (PreH21 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (intArray.full next n next_values)
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX next_values_2 : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (i + 1)) ” &&
  “ (((-k) - 1) <= last) ” &&
  “ (last < (i + 1)) ” &&
  “ ((0 : Int) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k (0 : Int) nearest) ” &&
  “ (PrefixPlacementState seats k (i + 1) last answer) ” &&
  “ (RightNearestSuffix seats k (0 : Int) next_values_2) ”
  &&  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full next n next_values_2)
) ∨
(
forall (seats : (List Int)) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) ,
forall (PreH1 : (((Znth i next_values (0 : Int)) - i) <= k)) (PreH2 : ((i - last) > k)) (PreH3 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH10 : (Pre k seats)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1) <= last)) (PreH16 : (last < i)) (PreH17 : ((0 : Int) <= nearest)) (PreH18 : (nearest <= (n + k))) (PreH19 : (RightNearest seats k (0 : Int) nearest)) (PreH20 : (PrefixPlacementState seats k i last answer)) (PreH21 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  TT && emp 
|--
  “ (PrefixPlacementState seats k (i + 1) last answer) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_3_split_goal_1 : Prop :=
  forall (seats : (List Int)) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) ,
forall (PreH1 : (((Znth i next_values (0 : Int)) - i) <= k)) (PreH2 : ((i - last) > k)) (PreH3 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (seats)))) (PreH6 : (1 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH10 : (Pre k seats)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (((-k) - 1) <= last)) (PreH16 : (last < i)) (PreH17 : ((0 : Int) <= nearest)) (PreH18 : (nearest <= (n + k))) (PreH19 : (RightNearest seats k (0 : Int) nearest)) (PreH20 : (PrefixPlacementState seats k i last answer)) (PreH21 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (PrefixPlacementState seats k (i + 1) last answer)

noncomputable def solver_entail_wit_5_4 : Prop :=
  (
forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH8 : (Pre k seats)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((-k) - 1) <= last)) (PreH14 : (last < i)) (PreH15 : ((0 : Int) <= nearest)) (PreH16 : (nearest <= (n + k))) (PreH17 : (RightNearest seats k (0 : Int) nearest)) (PreH18 : (PrefixPlacementState seats k i last answer)) (PreH19 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full next n next_values)
|--
  EX next_values_2 : (List Int),
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (i + 1)) ” &&
  “ (((-k) - 1) <= i) ” &&
  “ (i < (i + 1)) ” &&
  “ ((0 : Int) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k (0 : Int) nearest) ” &&
  “ (PrefixPlacementState seats k (i + 1) i answer) ” &&
  “ (RightNearestSuffix seats k (0 : Int) next_values_2) ”
  &&  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full next n next_values_2)
) ∨
(
forall (seats : (List Int)) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) ,
forall (PreH1 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH8 : (Pre k seats)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((-k) - 1) <= last)) (PreH14 : (last < i)) (PreH15 : ((0 : Int) <= nearest)) (PreH16 : (nearest <= (n + k))) (PreH17 : (RightNearest seats k (0 : Int) nearest)) (PreH18 : (PrefixPlacementState seats k i last answer)) (PreH19 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  TT && emp 
|--
  “ (PrefixPlacementState seats k (i + 1) i answer) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_4_split_goal_1 : Prop :=
  forall (seats : (List Int)) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) ,
forall (PreH1 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH8 : (Pre k seats)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= answer)) (PreH12 : (answer <= i)) (PreH13 : (((-k) - 1) <= last)) (PreH14 : (last < i)) (PreH15 : ((0 : Int) <= nearest)) (PreH16 : (nearest <= (n + k))) (PreH17 : (RightNearest seats k (0 : Int) nearest)) (PreH18 : (PrefixPlacementState seats k i last answer)) (PreH19 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (PrefixPlacementState seats k (i + 1) i answer)

noncomputable def solver_entail_wit_6 : Prop :=
  (
forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH7 : (Pre k seats)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= i)) (PreH12 : (((-k) - 1) <= last)) (PreH13 : (last < i)) (PreH14 : ((0 : Int) <= nearest)) (PreH15 : (nearest <= (n + k))) (PreH16 : (RightNearest seats k (0 : Int) nearest)) (PreH17 : (PrefixPlacementState seats k i last answer)) (PreH18 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full next n next_values)
|--
  EX next_values_2 : (List Int),
  “ (((-k) - 1) <= last) ” &&
  “ (last < n) ” &&
  “ ((0 : Int) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k (0 : Int) nearest) ” &&
  “ (PrefixPlacementState seats k n last answer) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_lib.Spec  k seats answer) ”
  &&  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full next n next_values_2)
) ∨
(
forall (seats : (List Int)) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH7 : (Pre k seats)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= i)) (PreH12 : (((-k) - 1) <= last)) (PreH13 : (last < i)) (PreH14 : ((0 : Int) <= nearest)) (PreH15 : (nearest <= (n + k))) (PreH16 : (RightNearest seats k (0 : Int) nearest)) (PreH17 : (PrefixPlacementState seats k i last answer)) (PreH18 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_lib.Spec  k seats answer) ” &&
  “ (PrefixPlacementState seats k n last answer) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 : Prop :=
  forall (seats : (List Int)) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH7 : (Pre k seats)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= i)) (PreH12 : (((-k) - 1) <= last)) (PreH13 : (last < i)) (PreH14 : ((0 : Int) <= nearest)) (PreH15 : (nearest <= (n + k))) (PreH16 : (RightNearest seats k (0 : Int) nearest)) (PreH17 : (PrefixPlacementState seats k i last answer)) (PreH18 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_lib.Spec  k seats answer)

noncomputable def solver_entail_wit_6_split_goal_2 : Prop :=
  forall (seats : (List Int)) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH7 : (Pre k seats)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= i)) (PreH12 : (((-k) - 1) <= last)) (PreH13 : (last < i)) (PreH14 : ((0 : Int) <= nearest)) (PreH15 : (nearest <= (n + k))) (PreH16 : (RightNearest seats k (0 : Int) nearest)) (PreH17 : (PrefixPlacementState seats k i last answer)) (PreH18 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (PrefixPlacementState seats k n last answer)

noncomputable def solver_return_wit_1 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (last : Int) (nearest : Int) (answer : Int) ,
forall (PreH1 : (((-k) - 1) <= last)) (PreH2 : (last < n)) (PreH3 : ((0 : Int) <= nearest)) (PreH4 : (nearest <= (n + k))) (PreH5 : (RightNearest seats k (0 : Int) nearest)) (PreH6 : (PrefixPlacementState seats k n last answer)) (PreH7 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_lib.Spec  k seats answer)) ,
  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_lib.Spec  k seats answer) ”
  &&  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (seats)))) (PreH2 : (1 <= k)) (PreH3 : (k <= ((@Zlength Int) (seats)))) (PreH4 : (((@Zlength Int) (seats)) <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (seats)))) -> (((Znth i seats (0 : Int)) = 48) ∨ ((Znth i seats (0 : Int)) = 49)))) (PreH6 : (Pre k seats)) ,
  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((0 : Int) <= n) ” &&
  “ ((n * sizeof(INT)) = (n * sizeof(INT))) ” &&
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= ((@Zlength Int) (seats))) ” &&
  “ (((@Zlength Int) (seats)) <= 200000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (seats)))) -> (((Znth i seats (0 : Int)) = 48) ∨ ((Znth i seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ”
  &&  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (suffix : (List Int)) (answer : Int) (last : Int) (i : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (n = ((@Zlength Int) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH7 : (Pre k seats)) (PreH8 : (answer = (0 : Int))) (PreH9 : (last = ((-k) - 1))) (PreH10 : ((-1) <= i)) (PreH11 : (i < n)) (PreH12 : ((i + 1) <= nearest)) (PreH13 : (nearest <= (n + k))) (PreH14 : (RightNearest seats k (i + 1) nearest)) (PreH15 : (RightNearestSuffix seats k (i + 1) suffix)) ,
  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg next (0 : Int) (i + 1))
  ** (intArray.seg next (i + 1) n suffix)
|--
  “ (i >= (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (last = ((-k) - 1)) ” &&
  “ ((-1) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k (i + 1) nearest) ” &&
  “ (RightNearestSuffix seats k (i + 1) suffix) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg next (0 : Int) (i + 1))
  ** (intArray.seg next (i + 1) n suffix)

noncomputable def solver_partial_solve_wit_3 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (suffix : (List Int)) (answer : Int) (last : Int) (i : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (i >= (0 : Int))) (PreH3 : (n = ((@Zlength Int) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH8 : (Pre k seats)) (PreH9 : (answer = (0 : Int))) (PreH10 : (last = ((-k) - 1))) (PreH11 : ((-1) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= nearest)) (PreH14 : (nearest <= (n + k))) (PreH15 : (RightNearest seats k (i + 1) nearest)) (PreH16 : (RightNearestSuffix seats k (i + 1) suffix)) ,
  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg next (0 : Int) (i + 1))
  ** (intArray.seg next (i + 1) n suffix)
|--
  “ ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49) ” &&
  “ (i >= (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (last = ((-k) - 1)) ” &&
  “ ((-1) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k (i + 1) nearest) ” &&
  “ (RightNearestSuffix seats k (i + 1) suffix) ”
  &&  (((next + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i next i (0 : Int) (i + 1))
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.seg next (i + 1) n suffix)

noncomputable def solver_partial_solve_wit_4 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (suffix : (List Int)) (answer : Int) (last : Int) (i : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (i >= (0 : Int))) (PreH3 : (n = ((@Zlength Int) (seats)))) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH8 : (Pre k seats)) (PreH9 : (answer = (0 : Int))) (PreH10 : (last = ((-k) - 1))) (PreH11 : ((-1) <= i)) (PreH12 : (i < n)) (PreH13 : ((i + 1) <= nearest)) (PreH14 : (nearest <= (n + k))) (PreH15 : (RightNearest seats k (i + 1) nearest)) (PreH16 : (RightNearestSuffix seats k (i + 1) suffix)) ,
  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg next (0 : Int) (i + 1))
  ** (intArray.seg next (i + 1) n suffix)
|--
  “ ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49) ” &&
  “ (i >= (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ (answer = (0 : Int)) ” &&
  “ (last = ((-k) - 1)) ” &&
  “ ((-1) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k (i + 1) nearest) ” &&
  “ (RightNearestSuffix seats k (i + 1) suffix) ”
  &&  (((next + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i next i (0 : Int) (i + 1))
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.seg next (i + 1) n suffix)

noncomputable def solver_partial_solve_wit_5 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (seats)))) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH7 : (Pre k seats)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= answer)) (PreH11 : (answer <= i)) (PreH12 : (((-k) - 1) <= last)) (PreH13 : (last < i)) (PreH14 : ((0 : Int) <= nearest)) (PreH15 : (nearest <= (n + k))) (PreH16 : (RightNearest seats k (0 : Int) nearest)) (PreH17 : (PrefixPlacementState seats k i last answer)) (PreH18 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full next n next_values)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= i) ” &&
  “ (((-k) - 1) <= last) ” &&
  “ (last < i) ” &&
  “ ((0 : Int) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k (0 : Int) nearest) ” &&
  “ (PrefixPlacementState seats k i last answer) ” &&
  “ (RightNearestSuffix seats k (0 : Int) next_values) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full next n next_values)

noncomputable def solver_partial_solve_wit_6 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (i : Int) (answer : Int) (last : Int) (nearest : Int) (next : Int) ,
forall (PreH1 : ((i - last) > k)) (PreH2 : ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (seats)))) (PreH5 : (1 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49)))) (PreH9 : (Pre k seats)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= answer)) (PreH13 : (answer <= i)) (PreH14 : (((-k) - 1) <= last)) (PreH15 : (last < i)) (PreH16 : ((0 : Int) <= nearest)) (PreH17 : (nearest <= (n + k))) (PreH18 : (RightNearest seats k (0 : Int) nearest)) (PreH19 : (PrefixPlacementState seats k i last answer)) (PreH20 : (RightNearestSuffix seats k (0 : Int) next_values)) ,
  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full next n next_values)
|--
  “ ((i - last) > k) ” &&
  “ ((Znth i (seats ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49) ” &&
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (seats))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j seats (0 : Int)) = 48) ∨ ((Znth j seats (0 : Int)) = 49))) ” &&
  “ (Pre k seats) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= i) ” &&
  “ (((-k) - 1) <= last) ” &&
  “ (last < i) ” &&
  “ ((0 : Int) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k (0 : Int) nearest) ” &&
  “ (PrefixPlacementState seats k i last answer) ” &&
  “ (RightNearestSuffix seats k (0 : Int) next_values) ”
  &&  (((next + (i * sizeof(INT)))) # Int |-> ((Znth i next_values (0 : Int))))
  ** (intArray.missing_i next i (0 : Int) n next_values)
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_7 : Prop :=
  forall (seats : (List Int)) (s : Int) (n : Int) (k : Int) (next_values : (List Int)) (last : Int) (nearest : Int) (answer : Int) (next : Int) ,
forall (PreH1 : (((-k) - 1) <= last)) (PreH2 : (last < n)) (PreH3 : ((0 : Int) <= nearest)) (PreH4 : (nearest <= (n + k))) (PreH5 : (RightNearest seats k (0 : Int) nearest)) (PreH6 : (PrefixPlacementState seats k n last answer)) (PreH7 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_lib.Spec  k seats answer)) ,
  (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full next n next_values)
|--
  “ (((-k) - 1) <= last) ” &&
  “ (last < n) ” &&
  “ ((0 : Int) <= nearest) ” &&
  “ (nearest <= (n + k)) ” &&
  “ (RightNearest seats k (0 : Int) nearest) ” &&
  “ (PrefixPlacementState seats k n last answer) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_lib.Spec  k seats answer) ”
  &&  (intArray.full next n next_values)
  ** (charArray.full s (n + 1) (seats ++ ((0 : Int) :: (@List.nil Int))))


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
  proof_of_solver_safety_wit_14 : solver_safety_wit_14
  proof_of_solver_safety_wit_15 : solver_safety_wit_15
  proof_of_solver_safety_wit_16 : solver_safety_wit_16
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
  proof_of_solver_return_wit_1 : solver_return_wit_1
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7
  proof_of_solver_safety_wit_17 : solver_safety_wit_17
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2
  proof_of_solver_entail_wit_3 : solver_entail_wit_3
  proof_of_solver_entail_wit_4 : solver_entail_wit_4
  proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1
  proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2
  proof_of_solver_entail_wit_5_3 : solver_entail_wit_5_3
  proof_of_solver_entail_wit_5_4 : solver_entail_wit_5_4
  proof_of_solver_entail_wit_6 : solver_entail_wit_6

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_goal
