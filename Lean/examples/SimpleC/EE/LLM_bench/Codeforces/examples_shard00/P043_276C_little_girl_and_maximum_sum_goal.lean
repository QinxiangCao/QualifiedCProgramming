import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_lib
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
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (1 <= ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (values)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Int × Int)) (queries)))) (PreH4 : (((@Zlength (Int × Int)) (queries)) <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (queries)))) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth i queries __default))) <= ((@Prod.snd Int Int) ((Znth i queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth i queries __default))) < ((@Zlength Int) (values)))))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH9 : (((@Zlength Int) (lefts)) = q)) (PreH10 : (((@Zlength Int) (rights)) = q)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> ((((@Prod.fst Int Int) ((Znth i queries __default))) = ((Znth i lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth i queries __default))) = ((Znth i rights (0 : Int)) - 1))))) ,
  ((( &( "diff" ) )) # Ptr |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength (Int × Int)) (queries)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (queries)))) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth i queries __default))) <= ((@Prod.snd Int Int) ((Znth i queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth i queries __default))) < ((@Zlength Int) (values)))))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH10 : (((@Zlength Int) (lefts)) = q)) (PreH11 : (((@Zlength Int) (rights)) = q)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> ((((@Prod.fst Int Int) ((Znth i queries __default))) = ((Znth i lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth i queries __default))) = ((Znth i rights (0 : Int)) - 1))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (int64Array.full retval (n + 1) ((@repeat_Z Int) ((0 : Int)) ((n + 1))))
  ** ((( &( "diff" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (intArray.full left q lefts)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** (int64Array.full a n values)
  ** (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) diff_data)
|--
  “ (((Znth i lefts (0 : Int)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i lefts (0 : Int)) - 1)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (intArray.full left q lefts)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** (int64Array.full a n values)
  ** (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) diff_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (int64Array.full diff (n + 1) diff_data)
  ** (intArray.full left q lefts)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** (int64Array.full a n values)
  ** (intArray.full right q rights)
|--
  “ (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (int64Array.full diff (n + 1) diff_data)
  ** (intArray.full left q lefts)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** (int64Array.full a n values)
  ** (intArray.full right q rights)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 : Prop :=
  (
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (int64Array.full diff (n + 1) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)))
  ** (intArray.full right q rights)
  ** (intArray.full left q lefts)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** (int64Array.full a n values)
|--
  “ (((Znth (Znth i rights (0 : Int)) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)) (0 : Int)) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (Znth i rights (0 : Int)) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)) (0 : Int)) - 1)) ”
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (int64Array.full diff (n + 1) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)))
  ** (intArray.full right q rights)
  ** (intArray.full left q lefts)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** (int64Array.full a n values)
|--
  “ (((Znth (Znth i rights (0 : Int)) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)) (0 : Int)) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (Znth i rights (0 : Int)) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)) (0 : Int)) - 1)) ”
)

noncomputable def solver_safety_wit_7_split_goal_1 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (int64Array.full diff (n + 1) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)))
  ** (intArray.full right q rights)
  ** (intArray.full left q lefts)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** (int64Array.full a n values)
|--
  “ (((Znth (Znth i rights (0 : Int)) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)) (0 : Int)) - 1) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_7_split_goal_2 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (int64Array.full diff (n + 1) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)))
  ** (intArray.full right q rights)
  ** (intArray.full left q lefts)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** (int64Array.full a n values)
|--
  “ ((-9223372036854775808) <= ((Znth (Znth i rights (0 : Int)) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)) (0 : Int)) - 1)) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (int64Array.full diff (n + 1) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)))
  ** (intArray.full right q rights)
  ** (intArray.full left q lefts)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** (int64Array.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (int64Array.full diff (n + 1) ((@replace_Znth Int) ((Znth i rights (0 : Int))) (((Znth (Znth i rights (0 : Int)) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)) (0 : Int)) - 1)) (((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)))))
  ** (intArray.full right q rights)
  ** (intArray.full left q lefts)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** (int64Array.full a n values)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (int64Array.full diff (n + 1) ((@replace_Znth Int) ((Znth i rights (0 : Int))) (((Znth (Znth i rights (0 : Int)) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)) (0 : Int)) - 1)) (((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)))))
  ** (intArray.full right q rights)
  ** (intArray.full left q lefts)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** (int64Array.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= q)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= q)) (PreH16 : (DifferencePrefix queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) diff_data)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= q)))) ,
  (int64Array.full diff (n + 1) ((@replace_Znth Int) (i) (((Znth i diff_data (0 : Int)) + (Znth (i - 1) diff_data (0 : Int)))) (diff_data)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= q)))) ,
  (int64Array.full diff (n + 1) ((@replace_Znth Int) (i) (((Znth i diff_data (0 : Int)) + (Znth (i - 1) diff_data (0 : Int)))) (diff_data)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= q)))) ,
  (int64Array.full diff (n + 1) diff_data)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
|--
  “ (((Znth i diff_data (0 : Int)) + (Znth (i - 1) diff_data (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i diff_data (0 : Int)) + (Znth (i - 1) diff_data (0 : Int)))) ”

noncomputable def solver_safety_wit_15 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= q)))) ,
  (int64Array.full diff (n + 1) diff_data)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_16 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= q)))) ,
  (int64Array.full diff (n + 1) diff_data)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_17 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (diff ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH4 : (((@Zlength Int) (lefts)) = q)) (PreH5 : (((@Zlength Int) (rights)) = q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 200000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH12 : (((@Zlength Int) (values_sorted)) = n)) (PreH13 : (((@Zlength Int) (frequencies)) = n)) (PreH14 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH15 : (((@Zlength Int) (tail)) = 1)) (PreH16 : (Permutation values values_sorted)) (PreH17 : (increasing values_sorted)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH19 : (CoverageProfile queries n frequencies)) (PreH20 : (Permutation frequencies frequencies_sorted)) (PreH21 : (increasing frequencies_sorted)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) ,
  ((( &( "answer" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** (int64Array.full a n values_sorted)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) (frequencies_sorted ++ tail))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_18 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (diff ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH4 : (((@Zlength Int) (lefts)) = q)) (PreH5 : (((@Zlength Int) (rights)) = q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 200000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH12 : (((@Zlength Int) (values_sorted)) = n)) (PreH13 : (((@Zlength Int) (frequencies)) = n)) (PreH14 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH15 : (((@Zlength Int) (tail)) = 1)) (PreH16 : (Permutation values values_sorted)) (PreH17 : (increasing values_sorted)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH19 : (CoverageProfile queries n frequencies)) (PreH20 : (Permutation frequencies frequencies_sorted)) (PreH21 : (increasing frequencies_sorted)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "answer" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** (int64Array.full a n values_sorted)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) (frequencies_sorted ++ tail))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_19 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  (int64Array.full diff (n + 1) (frequencies_sorted ++ tail))
  ** (int64Array.full a n values_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int64 |-> ((answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int))))))
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_20 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  (int64Array.full diff (n + 1) (frequencies_sorted ++ tail))
  ** (int64Array.full a n values_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int64 |-> ((answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int))))))
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_21 : Prop :=
  (
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  (int64Array.full diff (n + 1) (frequencies_sorted ++ tail))
  ** (int64Array.full a n values_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
|--
  “ ((answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int))))) ”
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  (int64Array.full diff (n + 1) (frequencies_sorted ++ tail))
  ** (int64Array.full a n values_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
|--
  “ ((answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int))))) ”
)

noncomputable def solver_safety_wit_21_split_goal_1 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  (int64Array.full diff (n + 1) (frequencies_sorted ++ tail))
  ** (int64Array.full a n values_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
|--
  “ ((answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int)))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_21_split_goal_2 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  (int64Array.full diff (n + 1) (frequencies_sorted ++ tail))
  ** (int64Array.full a n values_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
|--
  “ ((-9223372036854775808) <= (answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int))))) ”

noncomputable def solver_safety_wit_22 : Prop :=
  (
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  (int64Array.full diff (n + 1) (frequencies_sorted ++ tail))
  ** (int64Array.full a n values_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
|--
  “ (((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int)))) ”
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  (int64Array.full diff (n + 1) (frequencies_sorted ++ tail))
  ** (int64Array.full a n values_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
|--
  “ (((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_22_split_goal_1 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  (int64Array.full diff (n + 1) (frequencies_sorted ++ tail))
  ** (int64Array.full a n values_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
|--
  “ (((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_22_split_goal_2 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  (int64Array.full diff (n + 1) (frequencies_sorted ++ tail))
  ** (int64Array.full a n values_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
|--
  “ ((-9223372036854775808) <= ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int)))) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength (Int × Int)) (queries)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (queries)))) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth i queries __default))) <= ((@Prod.snd Int Int) ((Znth i queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth i queries __default))) < ((@Zlength Int) (values)))))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH10 : (((@Zlength Int) (lefts)) = q)) (PreH11 : (((@Zlength Int) (rights)) = q)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> ((((@Prod.fst Int Int) ((Znth i queries __default))) = ((Znth i lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth i queries __default))) = ((Znth i rights (0 : Int)) - 1))))) ,
  (int64Array.full retval (n + 1) ((@repeat_Z Int) ((0 : Int)) ((n + 1))))
  ** (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
|--
  EX diff_data : (List Int),
  “ (retval ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (DifferencePrefix queries n (0 : Int) diff_data) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-(0 : Int)) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= (0 : Int)))) ”
  &&  (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full retval (n + 1) diff_data)
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength (Int × Int)) (queries)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (queries)))) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth i queries __default))) <= ((@Prod.snd Int Int) ((Znth i queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth i queries __default))) < ((@Zlength Int) (values)))))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH10 : (((@Zlength Int) (lefts)) = q)) (PreH11 : (((@Zlength Int) (rights)) = q)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> ((((@Prod.fst Int Int) ((Znth i queries __default))) = ((Znth i lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth i queries __default))) = ((Znth i rights (0 : Int)) - 1))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-(0 : Int)) <= (Znth k ((@repeat_Z Int) ((0 : Int)) ((n + 1))) (0 : Int))) ∧ ((Znth k ((@repeat_Z Int) ((0 : Int)) ((n + 1))) (0 : Int)) <= (0 : Int)))) ” &&
  “ (DifferencePrefix queries n (0 : Int) ((@repeat_Z Int) ((0 : Int)) ((n + 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength (Int × Int)) (queries)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (queries)))) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth i queries __default))) <= ((@Prod.snd Int Int) ((Znth i queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth i queries __default))) < ((@Zlength Int) (values)))))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH10 : (((@Zlength Int) (lefts)) = q)) (PreH11 : (((@Zlength Int) (rights)) = q)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> ((((@Prod.fst Int Int) ((Znth i queries __default))) = ((Znth i lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth i queries __default))) = ((Znth i rights (0 : Int)) - 1))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-(0 : Int)) <= (Znth k ((@repeat_Z Int) ((0 : Int)) ((n + 1))) (0 : Int))) ∧ ((Znth k ((@repeat_Z Int) ((0 : Int)) ((n + 1))) (0 : Int)) <= (0 : Int))))

noncomputable def solver_entail_wit_1_split_goal_2 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= ((@Zlength Int) (values)))) (PreH3 : (((@Zlength Int) (values)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength (Int × Int)) (queries)) <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (queries)))) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth i queries __default))) <= ((@Prod.snd Int Int) ((Znth i queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth i queries __default))) < ((@Zlength Int) (values)))))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH10 : (((@Zlength Int) (lefts)) = q)) (PreH11 : (((@Zlength Int) (rights)) = q)) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> ((((@Prod.fst Int Int) ((Znth i queries __default))) = ((Znth i lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth i queries __default))) = ((Znth i rights (0 : Int)) - 1))))) ,
  (DifferencePrefix queries n (0 : Int) ((@repeat_Z Int) ((0 : Int)) ((n + 1))))

noncomputable def solver_entail_wit_2 : Prop :=
  (
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < q)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= q)) (PreH16 : (DifferencePrefix queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) diff_data)
|--
  “ ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1)) ” &&
  “ (((Znth i lefts (0 : Int)) - 1) < n) ” &&
  “ ((0 : Int) <= (Znth i rights (0 : Int))) ” &&
  “ ((Znth i rights (0 : Int)) <= n) ” &&
  “ (q <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (q >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i < q) ” &&
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ (DifferencePrefix queries n i diff_data) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i))) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "diff" ) )) # Ptr |-> (diff))
  ** (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) diff_data)
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (q <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (q >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < q)) (PreH8 : (diff ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH11 : (((@Zlength Int) (lefts)) = q)) (PreH12 : (((@Zlength Int) (rights)) = q)) (PreH13 : (1 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (1 <= q)) (PreH16 : (q <= 200000)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= q)) (PreH22 : (DifferencePrefix queries n i diff_data)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  TT && emp 
|--
  “ ((Znth i rights (0 : Int)) <= n) ” &&
  “ ((0 : Int) <= (Znth i rights (0 : Int))) ” &&
  “ (((Znth i lefts (0 : Int)) - 1) < n) ” &&
  “ ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (q <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (q >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < q)) (PreH8 : (diff ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH11 : (((@Zlength Int) (lefts)) = q)) (PreH12 : (((@Zlength Int) (rights)) = q)) (PreH13 : (1 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (1 <= q)) (PreH16 : (q <= 200000)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= q)) (PreH22 : (DifferencePrefix queries n i diff_data)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  ((Znth i rights (0 : Int)) <= n)

noncomputable def solver_entail_wit_2_split_goal_2 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (q <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (q >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < q)) (PreH8 : (diff ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH11 : (((@Zlength Int) (lefts)) = q)) (PreH12 : (((@Zlength Int) (rights)) = q)) (PreH13 : (1 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (1 <= q)) (PreH16 : (q <= 200000)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= q)) (PreH22 : (DifferencePrefix queries n i diff_data)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  ((0 : Int) <= (Znth i rights (0 : Int)))

noncomputable def solver_entail_wit_2_split_goal_3 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (q <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (q >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < q)) (PreH8 : (diff ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH11 : (((@Zlength Int) (lefts)) = q)) (PreH12 : (((@Zlength Int) (rights)) = q)) (PreH13 : (1 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (1 <= q)) (PreH16 : (q <= 200000)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= q)) (PreH22 : (DifferencePrefix queries n i diff_data)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (((Znth i lefts (0 : Int)) - 1) < n)

noncomputable def solver_entail_wit_2_split_goal_4 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (q <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (q >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < q)) (PreH8 : (diff ≠ (0 : Int))) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH11 : (((@Zlength Int) (lefts)) = q)) (PreH12 : (((@Zlength Int) (rights)) = q)) (PreH13 : (1 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (1 <= q)) (PreH16 : (q <= 200000)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= q)) (PreH22 : (DifferencePrefix queries n i diff_data)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))

noncomputable def solver_entail_wit_3 : Prop :=
  (
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (int64Array.full diff (n + 1) ((@replace_Znth Int) ((Znth i rights (0 : Int))) (((Znth (Znth i rights (0 : Int)) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)) (0 : Int)) - 1)) (((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)))))
  ** (intArray.full right q rights)
  ** (intArray.full left q lefts)
  ** (int64Array.full a n values)
|--
  EX diff_data_2 : (List Int),
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1)))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= q) ” &&
  “ (DifferencePrefix queries n (i + 1) diff_data_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-(i + 1)) <= (Znth k diff_data_2 (0 : Int))) ∧ ((Znth k diff_data_2 (0 : Int)) <= (i + 1)))) ”
  &&  (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) diff_data_2)
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-(i + 1)) <= (Znth k ((@replace_Znth Int) ((Znth i rights (0 : Int))) (((Znth (Znth i rights (0 : Int)) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)) (0 : Int)) - 1)) (((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)))) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) ((Znth i rights (0 : Int))) (((Znth (Znth i rights (0 : Int)) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)) (0 : Int)) - 1)) (((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)))) (0 : Int)) <= (i + 1)))) ” &&
  “ (DifferencePrefix queries n (i + 1) ((@replace_Znth Int) ((Znth i rights (0 : Int))) (((Znth (Znth i rights (0 : Int)) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)) (0 : Int)) - 1)) (((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-(i + 1)) <= (Znth k ((@replace_Znth Int) ((Znth i rights (0 : Int))) (((Znth (Znth i rights (0 : Int)) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)) (0 : Int)) - 1)) (((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)))) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) ((Znth i rights (0 : Int))) (((Znth (Znth i rights (0 : Int)) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)) (0 : Int)) - 1)) (((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)))) (0 : Int)) <= (i + 1))))

noncomputable def solver_entail_wit_3_split_goal_2 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (DifferencePrefix queries n (i + 1) ((@replace_Znth Int) ((Znth i rights (0 : Int))) (((Znth (Znth i rights (0 : Int)) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)) (0 : Int)) - 1)) (((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)))))

noncomputable def solver_entail_wit_4 : Prop :=
  (
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= q)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= q)) (PreH16 : (DifferencePrefix queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) diff_data)
|--
  EX diff_data_2 : (List Int),
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1)))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (CoveragePrefixState queries n 1 diff_data_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data_2 (0 : Int))) ∧ ((Znth k diff_data_2 (0 : Int)) <= q))) ”
  &&  (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) diff_data_2)
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= q)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= q)) (PreH16 : (DifferencePrefix queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= q))) ” &&
  “ (CoveragePrefixState queries n 1 diff_data) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= q)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= q)) (PreH16 : (DifferencePrefix queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= q)))

noncomputable def solver_entail_wit_4_split_goal_2 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= q)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= q)) (PreH16 : (DifferencePrefix queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (CoveragePrefixState queries n 1 diff_data)

noncomputable def solver_entail_wit_5 : Prop :=
  (
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= q)))) ,
  (int64Array.full diff (n + 1) ((@replace_Znth Int) (i) (((Znth i diff_data (0 : Int)) + (Znth (i - 1) diff_data (0 : Int)))) (diff_data)))
  ** (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
|--
  EX diff_data_2 : (List Int),
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1)))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (CoveragePrefixState queries n (i + 1) diff_data_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data_2 (0 : Int))) ∧ ((Znth k diff_data_2 (0 : Int)) <= q))) ”
  &&  (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) diff_data_2)
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= q)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k ((@replace_Znth Int) (i) (((Znth i diff_data (0 : Int)) + (Znth (i - 1) diff_data (0 : Int)))) (diff_data)) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) (i) (((Znth i diff_data (0 : Int)) + (Znth (i - 1) diff_data (0 : Int)))) (diff_data)) (0 : Int)) <= q))) ” &&
  “ (CoveragePrefixState queries n (i + 1) ((@replace_Znth Int) (i) (((Znth i diff_data (0 : Int)) + (Znth (i - 1) diff_data (0 : Int)))) (diff_data))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= q)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k ((@replace_Znth Int) (i) (((Znth i diff_data (0 : Int)) + (Znth (i - 1) diff_data (0 : Int)))) (diff_data)) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) (i) (((Znth i diff_data (0 : Int)) + (Znth (i - 1) diff_data (0 : Int)))) (diff_data)) (0 : Int)) <= q)))

noncomputable def solver_entail_wit_5_split_goal_2 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= q)))) ,
  (CoveragePrefixState queries n (i + 1) ((@replace_Znth Int) (i) (((Znth i diff_data (0 : Int)) + (Znth (i - 1) diff_data (0 : Int)))) (diff_data)))

noncomputable def solver_entail_wit_6 : Prop :=
  (
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= q)))) ,
  (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) diff_data)
|--
  EX frequencies : (List Int), EX tail : (List Int),
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ (((@Zlength Int) (frequencies)) = n) ” &&
  “ (((@Zlength Int) (tail)) = 1) ” &&
  “ (CoverageProfile queries n frequencies) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies (0 : Int))) ∧ ((Znth k frequencies (0 : Int)) <= q))) ”
  &&  (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff n frequencies)
  ** (int64Array.full (diff + (n * sizeof(INT64))) 1 tail)
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= q)))) ,
  (int64Array.full diff (n + 1) diff_data)
|--
  EX frequencies : (List Int), EX tail : (List Int),
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ (((@Zlength Int) (frequencies)) = n) ” &&
  “ (((@Zlength Int) (tail)) = 1) ” &&
  “ (CoverageProfile queries n frequencies) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies (0 : Int))) ∧ ((Znth k frequencies (0 : Int)) <= q))) ”
  &&  (int64Array.full diff n frequencies)
  ** (int64Array.full (diff + (n * sizeof(INT64))) 1 tail)
)

noncomputable def solver_entail_wit_7 : Prop :=
  (
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (frequencies : (List Int)) (tail : (List Int)) (diff : Int) (sorted : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (Permutation values sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (diff ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH7 : (((@Zlength Int) (lefts)) = q)) (PreH8 : (((@Zlength Int) (rights)) = q)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= q)) (PreH12 : (q <= 200000)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH15 : (((@Zlength Int) (frequencies)) = n)) (PreH16 : (((@Zlength Int) (tail)) = 1)) (PreH17 : (CoverageProfile queries n frequencies)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies (0 : Int))) ∧ ((Znth k frequencies (0 : Int)) <= q)))) ,
  (int64Array.full a n sorted)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff n frequencies)
  ** (int64Array.full (diff + (n * sizeof(INT64))) 1 tail)
|--
  EX values_sorted : (List Int), EX frequencies_2 : (List Int), EX tail_2 : (List Int),
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ (((@Zlength Int) (values_sorted)) = n) ” &&
  “ (((@Zlength Int) (frequencies_2)) = n) ” &&
  “ (((@Zlength Int) (tail_2)) = 1) ” &&
  “ (Permutation values values_sorted) ” &&
  “ (increasing values_sorted) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000))) ” &&
  “ (CoverageProfile queries n frequencies_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_2 (0 : Int))) ∧ ((Znth k frequencies_2 (0 : Int)) <= q))) ”
  &&  (int64Array.full a n values_sorted)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff n frequencies_2)
  ** (int64Array.full (diff + (n * sizeof(INT64))) 1 tail_2)
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (frequencies : (List Int)) (tail : (List Int)) (diff : Int) (sorted : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (Permutation values sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (diff ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH7 : (((@Zlength Int) (lefts)) = q)) (PreH8 : (((@Zlength Int) (rights)) = q)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= q)) (PreH12 : (q <= 200000)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH15 : (((@Zlength Int) (frequencies)) = n)) (PreH16 : (((@Zlength Int) (tail)) = 1)) (PreH17 : (CoverageProfile queries n frequencies)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies (0 : Int))) ∧ ((Znth k frequencies (0 : Int)) <= q)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 200000))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_split_goal_1 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (frequencies : (List Int)) (tail : (List Int)) (diff : Int) (sorted : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (Permutation values sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (diff ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH7 : (((@Zlength Int) (lefts)) = q)) (PreH8 : (((@Zlength Int) (rights)) = q)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= q)) (PreH12 : (q <= 200000)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH15 : (((@Zlength Int) (frequencies)) = n)) (PreH16 : (((@Zlength Int) (tail)) = 1)) (PreH17 : (CoverageProfile queries n frequencies)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies (0 : Int))) ∧ ((Znth k frequencies (0 : Int)) <= q)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 200000)))

noncomputable def solver_entail_wit_8 : Prop :=
  (
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (tail : (List Int)) (diff : Int) (sorted : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (Permutation frequencies sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (diff ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH7 : (((@Zlength Int) (lefts)) = q)) (PreH8 : (((@Zlength Int) (rights)) = q)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= q)) (PreH12 : (q <= 200000)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (tail)) = 1)) (PreH18 : (Permutation values values_sorted)) (PreH19 : (increasing values_sorted)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies (0 : Int))) ∧ ((Znth k frequencies (0 : Int)) <= q)))) ,
  (int64Array.full diff n sorted)
  ** (int64Array.full a n values_sorted)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full (diff + (n * sizeof(INT64))) 1 tail)
|--
  EX values_sorted_2 : (List Int), EX frequencies_2 : (List Int), EX frequencies_sorted : (List Int), EX tail_2 : (List Int),
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ (((@Zlength Int) (values_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (frequencies_2)) = n) ” &&
  “ (((@Zlength Int) (frequencies_sorted)) = n) ” &&
  “ (((@Zlength Int) (tail_2)) = 1) ” &&
  “ (Permutation values values_sorted_2) ” &&
  “ (increasing values_sorted_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted_2 (0 : Int))) ∧ ((Znth k values_sorted_2 (0 : Int)) <= 200000))) ” &&
  “ (CoverageProfile queries n frequencies_2) ” &&
  “ (Permutation frequencies_2 frequencies_sorted) ” &&
  “ (increasing frequencies_sorted) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q))) ”
  &&  (int64Array.full a n values_sorted_2)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) (frequencies_sorted ++ tail_2))
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (tail : (List Int)) (diff : Int) (sorted : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (Permutation frequencies sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (diff ≠ (0 : Int))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH7 : (((@Zlength Int) (lefts)) = q)) (PreH8 : (((@Zlength Int) (rights)) = q)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= q)) (PreH12 : (q <= 200000)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (tail)) = 1)) (PreH18 : (Permutation values values_sorted)) (PreH19 : (increasing values_sorted)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies (0 : Int))) ∧ ((Znth k frequencies (0 : Int)) <= q)))) ,
  (int64Array.full diff n sorted)
  ** (int64Array.full (diff + (n * sizeof(INT64))) 1 tail)
|--
  EX frequencies_2 : (List Int), EX frequencies_sorted : (List Int), EX tail_2 : (List Int),
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ (((@Zlength Int) (values_sorted)) = n) ” &&
  “ (((@Zlength Int) (frequencies_2)) = n) ” &&
  “ (((@Zlength Int) (frequencies_sorted)) = n) ” &&
  “ (((@Zlength Int) (tail_2)) = 1) ” &&
  “ (Permutation values values_sorted) ” &&
  “ (increasing values_sorted) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000))) ” &&
  “ (CoverageProfile queries n frequencies_2) ” &&
  “ (Permutation frequencies_2 frequencies_sorted) ” &&
  “ (increasing frequencies_sorted) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q))) ”
  &&  (int64Array.full diff (n + 1) (frequencies_sorted ++ tail_2))
)

noncomputable def solver_entail_wit_9 : Prop :=
  (
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (diff ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH4 : (((@Zlength Int) (lefts)) = q)) (PreH5 : (((@Zlength Int) (rights)) = q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 200000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH12 : (((@Zlength Int) (values_sorted)) = n)) (PreH13 : (((@Zlength Int) (frequencies)) = n)) (PreH14 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH15 : (((@Zlength Int) (tail)) = 1)) (PreH16 : (Permutation values values_sorted)) (PreH17 : (increasing values_sorted)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH19 : (CoverageProfile queries n frequencies)) (PreH20 : (Permutation frequencies frequencies_sorted)) (PreH21 : (increasing frequencies_sorted)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) ,
  (int64Array.full a n values_sorted)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) (frequencies_sorted ++ tail))
|--
  EX values_sorted_2 : (List Int), EX frequencies_2 : (List Int), EX frequencies_sorted_2 : (List Int), EX tail_2 : (List Int),
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (values_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (frequencies_2)) = n) ” &&
  “ (((@Zlength Int) (frequencies_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (tail_2)) = 1) ” &&
  “ (Permutation values values_sorted_2) ” &&
  “ (increasing values_sorted_2) ” &&
  “ (CoverageProfile queries n frequencies_2) ” &&
  “ (Permutation frequencies_2 frequencies_sorted_2) ” &&
  “ (increasing frequencies_sorted_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted_2 (0 : Int))) ∧ ((Znth k values_sorted_2 (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted_2 (0 : Int))) ∧ ((Znth k frequencies_sorted_2 (0 : Int)) <= q))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (((0 : Int) * 200000) * q)) ” &&
  “ (DotProductPrefix values_sorted_2 frequencies_sorted_2 (0 : Int) (0 : Int)) ”
  &&  (int64Array.full a n values_sorted_2)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) (frequencies_sorted_2 ++ tail_2))
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (diff ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH4 : (((@Zlength Int) (lefts)) = q)) (PreH5 : (((@Zlength Int) (rights)) = q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 200000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH12 : (((@Zlength Int) (values_sorted)) = n)) (PreH13 : (((@Zlength Int) (frequencies)) = n)) (PreH14 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH15 : (((@Zlength Int) (tail)) = 1)) (PreH16 : (Permutation values values_sorted)) (PreH17 : (increasing values_sorted)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH19 : (CoverageProfile queries n frequencies)) (PreH20 : (Permutation frequencies frequencies_sorted)) (PreH21 : (increasing frequencies_sorted)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) ,
  TT && emp 
|--
  “ (DotProductPrefix values_sorted frequencies_sorted (0 : Int) (0 : Int)) ” &&
  “ (Permutation values frequencies_sorted) ” &&
  “ (CoverageProfile queries n values) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_split_goal_1 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (diff ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH4 : (((@Zlength Int) (lefts)) = q)) (PreH5 : (((@Zlength Int) (rights)) = q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 200000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH12 : (((@Zlength Int) (values_sorted)) = n)) (PreH13 : (((@Zlength Int) (frequencies)) = n)) (PreH14 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH15 : (((@Zlength Int) (tail)) = 1)) (PreH16 : (Permutation values values_sorted)) (PreH17 : (increasing values_sorted)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH19 : (CoverageProfile queries n frequencies)) (PreH20 : (Permutation frequencies frequencies_sorted)) (PreH21 : (increasing frequencies_sorted)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) ,
  (DotProductPrefix values_sorted frequencies_sorted (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_9_split_goal_2 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (diff ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH4 : (((@Zlength Int) (lefts)) = q)) (PreH5 : (((@Zlength Int) (rights)) = q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 200000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH12 : (((@Zlength Int) (values_sorted)) = n)) (PreH13 : (((@Zlength Int) (frequencies)) = n)) (PreH14 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH15 : (((@Zlength Int) (tail)) = 1)) (PreH16 : (Permutation values values_sorted)) (PreH17 : (increasing values_sorted)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH19 : (CoverageProfile queries n frequencies)) (PreH20 : (Permutation frequencies frequencies_sorted)) (PreH21 : (increasing frequencies_sorted)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) ,
  (Permutation values frequencies_sorted)

noncomputable def solver_entail_wit_9_split_goal_3 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (diff ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH4 : (((@Zlength Int) (lefts)) = q)) (PreH5 : (((@Zlength Int) (rights)) = q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 200000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH12 : (((@Zlength Int) (values_sorted)) = n)) (PreH13 : (((@Zlength Int) (frequencies)) = n)) (PreH14 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH15 : (((@Zlength Int) (tail)) = 1)) (PreH16 : (Permutation values values_sorted)) (PreH17 : (increasing values_sorted)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH19 : (CoverageProfile queries n frequencies)) (PreH20 : (Permutation frequencies frequencies_sorted)) (PreH21 : (increasing frequencies_sorted)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) ,
  (CoverageProfile queries n values)

noncomputable def solver_entail_wit_10 : Prop :=
  (
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  (int64Array.full diff (n + 1) (frequencies_sorted ++ tail))
  ** (int64Array.full a n values_sorted)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
|--
  EX values_sorted_2 : (List Int), EX frequencies_2 : (List Int), EX frequencies_sorted_2 : (List Int), EX tail_2 : (List Int),
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (values_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (frequencies_2)) = n) ” &&
  “ (((@Zlength Int) (frequencies_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (tail_2)) = 1) ” &&
  “ (Permutation values values_sorted_2) ” &&
  “ (increasing values_sorted_2) ” &&
  “ (CoverageProfile queries n frequencies_2) ” &&
  “ (Permutation frequencies_2 frequencies_sorted_2) ” &&
  “ (increasing frequencies_sorted_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted_2 (0 : Int))) ∧ ((Znth k values_sorted_2 (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted_2 (0 : Int))) ∧ ((Znth k frequencies_sorted_2 (0 : Int)) <= q))) ” &&
  “ ((0 : Int) <= (answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int))))) ” &&
  “ ((answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int)))) <= (((i + 1) * 200000) * q)) ” &&
  “ (DotProductPrefix values_sorted_2 frequencies_sorted_2 (i + 1) (answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int))))) ”
  &&  (int64Array.full a n values_sorted_2)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) (frequencies_sorted_2 ++ tail_2))
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  TT && emp 
|--
  “ (DotProductPrefix values_sorted frequencies_sorted (i + 1) (answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int))))) ” &&
  “ ((answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int)))) <= (((i + 1) * 200000) * q)) ” &&
  “ ((0 : Int) <= (answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int))))) ” &&
  “ (Permutation values frequencies_sorted) ” &&
  “ (CoverageProfile queries n values) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_split_goal_1 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  (DotProductPrefix values_sorted frequencies_sorted (i + 1) (answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int)))))

noncomputable def solver_entail_wit_10_split_goal_2 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  ((answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int)))) <= (((i + 1) * 200000) * q))

noncomputable def solver_entail_wit_10_split_goal_3 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  ((0 : Int) <= (answer + ((Znth i values_sorted (0 : Int)) * (Znth i (frequencies_sorted ++ tail) (0 : Int)))))

noncomputable def solver_entail_wit_10_split_goal_4 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  (Permutation values frequencies_sorted)

noncomputable def solver_entail_wit_10_split_goal_5 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  (CoverageProfile queries n values)

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  (int64Array.full a n values_sorted)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
|--
  EX values_after : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_lib.Spec  values queries answer) ” &&
  “ (Permutation values values_after) ”
  &&  (int64Array.full a n values_after)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
) ∨
(
forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_lib.Spec  values queries answer) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (n : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_lib.Spec  values queries answer)

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (1 <= ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (values)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Int × Int)) (queries)))) (PreH4 : (((@Zlength (Int × Int)) (queries)) <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (queries)))) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth i queries __default))) <= ((@Prod.snd Int Int) ((Znth i queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth i queries __default))) < ((@Zlength Int) (values)))))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH9 : (((@Zlength Int) (lefts)) = q)) (PreH10 : (((@Zlength Int) (rights)) = q)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> ((((@Prod.fst Int Int) ((Znth i queries __default))) = ((Znth i lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth i queries __default))) = ((Znth i rights (0 : Int)) - 1))))) ,
  (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
|--
  “ ((0 : Int) <= (n + 1)) ” &&
  “ ((n + 1) = (n + 1)) ” &&
  “ (sizeof(INT64) = sizeof(INT64)) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 200000) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength (Int × Int)) (queries)) <= 200000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 200000))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (queries)))) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth i queries __default))) <= ((@Prod.snd Int Int) ((Znth i queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth i queries __default))) < ((@Zlength Int) (values))))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> ((((@Prod.fst Int Int) ((Znth i queries __default))) = ((Znth i lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth i queries __default))) = ((Znth i rights (0 : Int)) - 1)))) ”
  &&  (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) diff_data)
|--
  “ ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1)) ” &&
  “ (((Znth i lefts (0 : Int)) - 1) < n) ” &&
  “ ((0 : Int) <= (Znth i rights (0 : Int))) ” &&
  “ ((Znth i rights (0 : Int)) <= n) ” &&
  “ (q <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (q >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i < q) ” &&
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ (DifferencePrefix queries n i diff_data) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i))) ”
  &&  (((left + (i * sizeof(INT)))) # Int |-> ((Znth i lefts (0 : Int))))
  ** (intArray.missing_i left i (0 : Int) q lefts)
  ** (int64Array.full a n values)
  ** (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) diff_data)

noncomputable def solver_partial_solve_wit_3 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (intArray.full left q lefts)
  ** (int64Array.full a n values)
  ** (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) diff_data)
|--
  “ ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1)) ” &&
  “ (((Znth i lefts (0 : Int)) - 1) < n) ” &&
  “ ((0 : Int) <= (Znth i rights (0 : Int))) ” &&
  “ ((Znth i rights (0 : Int)) <= n) ” &&
  “ (q <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (q >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i < q) ” &&
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ (DifferencePrefix queries n i diff_data) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i))) ”
  &&  (((diff + (((Znth i lefts (0 : Int)) - 1) * sizeof(INT64)))) # Int64 |-> ((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int))))
  ** (int64Array.missing_i diff ((Znth i lefts (0 : Int)) - 1) (0 : Int) (n + 1) diff_data)
  ** (intArray.full left q lefts)
  ** (int64Array.full a n values)
  ** (intArray.full right q rights)

noncomputable def solver_partial_solve_wit_4 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (int64Array.full diff (n + 1) diff_data)
  ** (intArray.full left q lefts)
  ** (int64Array.full a n values)
  ** (intArray.full right q rights)
|--
  “ ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1)) ” &&
  “ (((Znth i lefts (0 : Int)) - 1) < n) ” &&
  “ ((0 : Int) <= (Znth i rights (0 : Int))) ” &&
  “ ((Znth i rights (0 : Int)) <= n) ” &&
  “ (q <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (q >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i < q) ” &&
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ (DifferencePrefix queries n i diff_data) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i))) ”
  &&  (((diff + (((Znth i lefts (0 : Int)) - 1) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i diff ((Znth i lefts (0 : Int)) - 1) (0 : Int) (n + 1) diff_data)
  ** (intArray.full left q lefts)
  ** (int64Array.full a n values)
  ** (intArray.full right q rights)

noncomputable def solver_partial_solve_wit_5 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (int64Array.full diff (n + 1) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)))
  ** (intArray.full left q lefts)
  ** (int64Array.full a n values)
  ** (intArray.full right q rights)
|--
  “ ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1)) ” &&
  “ (((Znth i lefts (0 : Int)) - 1) < n) ” &&
  “ ((0 : Int) <= (Znth i rights (0 : Int))) ” &&
  “ ((Znth i rights (0 : Int)) <= n) ” &&
  “ (q <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (q >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i < q) ” &&
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ (DifferencePrefix queries n i diff_data) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i))) ”
  &&  (((right + (i * sizeof(INT)))) # Int |-> ((Znth i rights (0 : Int))))
  ** (intArray.missing_i right i (0 : Int) q rights)
  ** (int64Array.full diff (n + 1) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)))
  ** (intArray.full left q lefts)
  ** (int64Array.full a n values)

noncomputable def solver_partial_solve_wit_6 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)))
  ** (intArray.full left q lefts)
  ** (int64Array.full a n values)
|--
  “ ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1)) ” &&
  “ (((Znth i lefts (0 : Int)) - 1) < n) ” &&
  “ ((0 : Int) <= (Znth i rights (0 : Int))) ” &&
  “ ((Znth i rights (0 : Int)) <= n) ” &&
  “ (q <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (q >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i < q) ” &&
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ (DifferencePrefix queries n i diff_data) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i))) ”
  &&  (((diff + ((Znth i rights (0 : Int)) * sizeof(INT64)))) # Int64 |-> ((Znth (Znth i rights (0 : Int)) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)) (0 : Int))))
  ** (int64Array.missing_i diff (Znth i rights (0 : Int)) (0 : Int) (n + 1) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)))
  ** (intArray.full right q rights)
  ** (intArray.full left q lefts)
  ** (int64Array.full a n values)

noncomputable def solver_partial_solve_wit_7 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1))) (PreH2 : (((Znth i lefts (0 : Int)) - 1) < n)) (PreH3 : ((0 : Int) <= (Znth i rights (0 : Int)))) (PreH4 : ((Znth i rights (0 : Int)) <= n)) (PreH5 : (q <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < q)) (PreH10 : (diff ≠ (0 : Int))) (PreH11 : (n = ((@Zlength Int) (values)))) (PreH12 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH13 : (((@Zlength Int) (lefts)) = q)) (PreH14 : (((@Zlength Int) (rights)) = q)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= q)) (PreH18 : (q <= 200000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= q)) (PreH24 : (DifferencePrefix queries n i diff_data)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i)))) ,
  (int64Array.full diff (n + 1) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)))
  ** (intArray.full right q rights)
  ** (intArray.full left q lefts)
  ** (int64Array.full a n values)
|--
  “ ((0 : Int) <= ((Znth i lefts (0 : Int)) - 1)) ” &&
  “ (((Znth i lefts (0 : Int)) - 1) < n) ” &&
  “ ((0 : Int) <= (Znth i rights (0 : Int))) ” &&
  “ ((Znth i rights (0 : Int)) <= n) ” &&
  “ (q <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (q >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i < q) ” &&
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ (DifferencePrefix queries n i diff_data) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-i) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= i))) ”
  &&  (((diff + ((Znth i rights (0 : Int)) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i diff (Znth i rights (0 : Int)) (0 : Int) (n + 1) ((@replace_Znth Int) (((Znth i lefts (0 : Int)) - 1)) (((Znth ((Znth i lefts (0 : Int)) - 1) diff_data (0 : Int)) + 1)) (diff_data)))
  ** (intArray.full right q rights)
  ** (intArray.full left q lefts)
  ** (int64Array.full a n values)

noncomputable def solver_partial_solve_wit_8 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= q)))) ,
  (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) diff_data)
|--
  “ (i < n) ” &&
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1)))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (CoveragePrefixState queries n i diff_data) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= q))) ”
  &&  (((diff + (i * sizeof(INT64)))) # Int64 |-> ((Znth i diff_data (0 : Int))))
  ** (int64Array.missing_i diff i (0 : Int) (n + 1) diff_data)
  ** (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)

noncomputable def solver_partial_solve_wit_9 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= q)))) ,
  (int64Array.full diff (n + 1) diff_data)
  ** (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
|--
  “ (i < n) ” &&
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1)))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (CoveragePrefixState queries n i diff_data) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= q))) ”
  &&  (((diff + ((i - 1) * sizeof(INT64)))) # Int64 |-> ((Znth (i - 1) diff_data (0 : Int))))
  ** (int64Array.missing_i diff (i - 1) (0 : Int) (n + 1) diff_data)
  ** (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)

noncomputable def solver_partial_solve_wit_10 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (diff_data : (List Int)) (diff : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1))))) (PreH14 : (1 <= i)) (PreH15 : (i <= n)) (PreH16 : (CoveragePrefixState queries n i diff_data)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= q)))) ,
  (int64Array.full diff (n + 1) diff_data)
  ** (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
|--
  “ (i < n) ” &&
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((@Prod.fst Int Int) ((Znth k queries __default))) = ((Znth k lefts (0 : Int)) - 1)) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) = ((Znth k rights (0 : Int)) - 1)))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (CoveragePrefixState queries n i diff_data) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((-q) <= (Znth k diff_data (0 : Int))) ∧ ((Znth k diff_data (0 : Int)) <= q))) ”
  &&  (((diff + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i diff i (0 : Int) (n + 1) diff_data)
  ** (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)

noncomputable def solver_partial_solve_wit_11 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (frequencies : (List Int)) (tail : (List Int)) (diff : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (diff ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH4 : (((@Zlength Int) (lefts)) = q)) (PreH5 : (((@Zlength Int) (rights)) = q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 200000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH12 : (((@Zlength Int) (frequencies)) = n)) (PreH13 : (((@Zlength Int) (tail)) = 1)) (PreH14 : (CoverageProfile queries n frequencies)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies (0 : Int))) ∧ ((Znth k frequencies (0 : Int)) <= q)))) ,
  (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff n frequencies)
  ** (int64Array.full (diff + (n * sizeof(INT64))) 1 tail)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (sizeof(INT64) = sizeof(INT64)) ” &&
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ (((@Zlength Int) (frequencies)) = n) ” &&
  “ (((@Zlength Int) (tail)) = 1) ” &&
  “ (CoverageProfile queries n frequencies) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies (0 : Int))) ∧ ((Znth k frequencies (0 : Int)) <= q))) ”
  &&  (int64Array.full a n values)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff n frequencies)
  ** (int64Array.full (diff + (n * sizeof(INT64))) 1 tail)

noncomputable def solver_partial_solve_wit_12 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (tail : (List Int)) (diff : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (diff ≠ (0 : Int))) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH4 : (((@Zlength Int) (lefts)) = q)) (PreH5 : (((@Zlength Int) (rights)) = q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 200000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH12 : (((@Zlength Int) (values_sorted)) = n)) (PreH13 : (((@Zlength Int) (frequencies)) = n)) (PreH14 : (((@Zlength Int) (tail)) = 1)) (PreH15 : (Permutation values values_sorted)) (PreH16 : (increasing values_sorted)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH18 : (CoverageProfile queries n frequencies)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies (0 : Int))) ∧ ((Znth k frequencies (0 : Int)) <= q)))) ,
  (int64Array.full a n values_sorted)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff n frequencies)
  ** (int64Array.full (diff + (n * sizeof(INT64))) 1 tail)
|--
  “ (n = ((@Zlength Int) (frequencies))) ” &&
  “ (sizeof(INT64) = sizeof(INT64)) ” &&
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ (((@Zlength Int) (values_sorted)) = n) ” &&
  “ (((@Zlength Int) (frequencies)) = n) ” &&
  “ (((@Zlength Int) (tail)) = 1) ” &&
  “ (Permutation values values_sorted) ” &&
  “ (increasing values_sorted) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000))) ” &&
  “ (CoverageProfile queries n frequencies) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies (0 : Int))) ∧ ((Znth k frequencies (0 : Int)) <= q))) ”
  &&  (int64Array.full diff n frequencies)
  ** (int64Array.full a n values_sorted)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full (diff + (n * sizeof(INT64))) 1 tail)

noncomputable def solver_partial_solve_wit_13 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  (int64Array.full a n values_sorted)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) (frequencies_sorted ++ tail))
|--
  “ (i < n) ” &&
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (values_sorted)) = n) ” &&
  “ (((@Zlength Int) (frequencies)) = n) ” &&
  “ (((@Zlength Int) (frequencies_sorted)) = n) ” &&
  “ (((@Zlength Int) (tail)) = 1) ” &&
  “ (Permutation values values_sorted) ” &&
  “ (increasing values_sorted) ” &&
  “ (CoverageProfile queries n frequencies) ” &&
  “ (Permutation frequencies frequencies_sorted) ” &&
  “ (increasing frequencies_sorted) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q))) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((i * 200000) * q)) ” &&
  “ (DotProductPrefix values_sorted frequencies_sorted i answer) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values_sorted (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values_sorted)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) (frequencies_sorted ++ tail))

noncomputable def solver_partial_solve_wit_14 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  (int64Array.full a n values_sorted)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) (frequencies_sorted ++ tail))
|--
  “ (i < n) ” &&
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (values_sorted)) = n) ” &&
  “ (((@Zlength Int) (frequencies)) = n) ” &&
  “ (((@Zlength Int) (frequencies_sorted)) = n) ” &&
  “ (((@Zlength Int) (tail)) = 1) ” &&
  “ (Permutation values values_sorted) ” &&
  “ (increasing values_sorted) ” &&
  “ (CoverageProfile queries n frequencies) ” &&
  “ (Permutation frequencies frequencies_sorted) ” &&
  “ (increasing frequencies_sorted) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q))) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((i * 200000) * q)) ” &&
  “ (DotProductPrefix values_sorted frequencies_sorted i answer) ”
  &&  (((diff + (i * sizeof(INT64)))) # Int64 |-> ((Znth i (frequencies_sorted ++ tail) (0 : Int))))
  ** (int64Array.missing_i diff i (0 : Int) (n + 1) (frequencies_sorted ++ tail))
  ** (int64Array.full a n values_sorted)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)

noncomputable def solver_partial_solve_wit_15 : Prop :=
  forall (values : (List Int)) (queries : (List (Int × Int))) (lefts : (List Int)) (rights : (List Int)) (a : Int) (n : Int) (left : Int) (right : Int) (q : Int) (values_sorted : (List Int)) (frequencies : (List Int)) (frequencies_sorted : (List Int)) (tail : (List Int)) (diff : Int) (i : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (diff ≠ (0 : Int))) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (q = ((@Zlength (Int × Int)) (queries)))) (PreH5 : (((@Zlength Int) (lefts)) = q)) (PreH6 : (((@Zlength Int) (rights)) = q)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= q)) (PreH10 : (q <= 200000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (((@Zlength Int) (values_sorted)) = n)) (PreH16 : (((@Zlength Int) (frequencies)) = n)) (PreH17 : (((@Zlength Int) (frequencies_sorted)) = n)) (PreH18 : (((@Zlength Int) (tail)) = 1)) (PreH19 : (Permutation values values_sorted)) (PreH20 : (increasing values_sorted)) (PreH21 : (CoverageProfile queries n frequencies)) (PreH22 : (Permutation frequencies frequencies_sorted)) (PreH23 : (increasing frequencies_sorted)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q)))) (PreH26 : ((0 : Int) <= answer)) (PreH27 : (answer <= ((i * 200000) * q))) (PreH28 : (DotProductPrefix values_sorted frequencies_sorted i answer)) ,
  (int64Array.full a n values_sorted)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)
  ** (int64Array.full diff (n + 1) (frequencies_sorted ++ tail))
|--
  “ (i >= n) ” &&
  “ (diff ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (q = ((@Zlength (Int × Int)) (queries))) ” &&
  “ (((@Zlength Int) (lefts)) = q) ” &&
  “ (((@Zlength Int) (rights)) = q) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < q)) -> ((((0 : Int) <= ((@Prod.fst Int Int) ((Znth k queries __default)))) ∧ (((@Prod.fst Int Int) ((Znth k queries __default))) <= ((@Prod.snd Int Int) ((Znth k queries __default))))) ∧ (((@Prod.snd Int Int) ((Znth k queries __default))) < n))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (values_sorted)) = n) ” &&
  “ (((@Zlength Int) (frequencies)) = n) ” &&
  “ (((@Zlength Int) (frequencies_sorted)) = n) ” &&
  “ (((@Zlength Int) (tail)) = 1) ” &&
  “ (Permutation values values_sorted) ” &&
  “ (increasing values_sorted) ” &&
  “ (CoverageProfile queries n frequencies) ” &&
  “ (Permutation frequencies frequencies_sorted) ” &&
  “ (increasing frequencies_sorted) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values_sorted (0 : Int))) ∧ ((Znth k values_sorted (0 : Int)) <= 200000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k frequencies_sorted (0 : Int))) ∧ ((Znth k frequencies_sorted (0 : Int)) <= q))) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((i * 200000) * q)) ” &&
  “ (DotProductPrefix values_sorted frequencies_sorted i answer) ”
  &&  (int64Array.full diff (((@Zlength Int) (values)) + 1) (frequencies_sorted ++ tail))
  ** (int64Array.full a n values_sorted)
  ** (intArray.full left q lefts)
  ** (intArray.full right q rights)


structure VC_Correct : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1
  proof_of_solver_safety_wit_2 : solver_safety_wit_2
  proof_of_solver_safety_wit_3 : solver_safety_wit_3
  proof_of_solver_safety_wit_4 : solver_safety_wit_4
  proof_of_solver_safety_wit_5 : solver_safety_wit_5
  proof_of_solver_safety_wit_6 : solver_safety_wit_6
  proof_of_solver_safety_wit_8 : solver_safety_wit_8
  proof_of_solver_safety_wit_9 : solver_safety_wit_9
  proof_of_solver_safety_wit_10 : solver_safety_wit_10
  proof_of_solver_safety_wit_11 : solver_safety_wit_11
  proof_of_solver_safety_wit_12 : solver_safety_wit_12
  proof_of_solver_safety_wit_13 : solver_safety_wit_13
  proof_of_solver_safety_wit_14 : solver_safety_wit_14
  proof_of_solver_safety_wit_15 : solver_safety_wit_15
  proof_of_solver_safety_wit_16 : solver_safety_wit_16
  proof_of_solver_safety_wit_17 : solver_safety_wit_17
  proof_of_solver_safety_wit_18 : solver_safety_wit_18
  proof_of_solver_safety_wit_19 : solver_safety_wit_19
  proof_of_solver_safety_wit_20 : solver_safety_wit_20
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7
  proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8
  proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9
  proof_of_solver_partial_solve_wit_10 : solver_partial_solve_wit_10
  proof_of_solver_partial_solve_wit_11 : solver_partial_solve_wit_11
  proof_of_solver_partial_solve_wit_12 : solver_partial_solve_wit_12
  proof_of_solver_partial_solve_wit_13 : solver_partial_solve_wit_13
  proof_of_solver_partial_solve_wit_14 : solver_partial_solve_wit_14
  proof_of_solver_partial_solve_wit_15 : solver_partial_solve_wit_15
  proof_of_solver_safety_wit_7 : solver_safety_wit_7
  proof_of_solver_safety_wit_21 : solver_safety_wit_21
  proof_of_solver_safety_wit_22 : solver_safety_wit_22
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2 : solver_entail_wit_2
  proof_of_solver_entail_wit_3 : solver_entail_wit_3
  proof_of_solver_entail_wit_4 : solver_entail_wit_4
  proof_of_solver_entail_wit_5 : solver_entail_wit_5
  proof_of_solver_entail_wit_6 : solver_entail_wit_6
  proof_of_solver_entail_wit_7 : solver_entail_wit_7
  proof_of_solver_entail_wit_8 : solver_entail_wit_8
  proof_of_solver_entail_wit_9 : solver_entail_wit_9
  proof_of_solver_entail_wit_10 : solver_entail_wit_10
  proof_of_solver_return_wit_1 : solver_return_wit_1

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_goal
