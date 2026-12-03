import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_lib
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
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (1 <= ((@Zlength (Int × Int)) (students)))) (PreH2 : (((@Zlength (Int × Int)) (students)) <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ (((@Prod.fst Int Int) ((Znth i students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth i students __default)))) ∧ (((@Prod.snd Int Int) ((Znth i students __default))) <= 10000))))) (PreH6 : (n = ((@Zlength (Int × Int)) (students)))) (PreH7 : (((@Zlength Int) (raw)) = (2 * n))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw (0 : Int)) = ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ ((Znth ((2 * i) + 1) raw (0 : Int)) = ((@Prod.snd Int Int) ((Znth i students __default))))))) ,
  ((( &( "total" ) )) # Ptr |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full a (2 * n) raw)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (retval : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (Permutation students sorted)) (PreH2 : (CandidatesSorted sorted)) (PreH3 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH4 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth i sorted __default)))) ∧ ((Znth ((2 * i) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth i sorted __default))))))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (1 <= ((@Zlength (Int × Int)) (students)))) (PreH8 : (((@Zlength (Int × Int)) (students)) <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ (((@Prod.fst Int Int) ((Znth i students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth i students __default)))) ∧ (((@Prod.snd Int Int) ((Znth i students __default))) <= 10000))))) (PreH12 : (n = ((@Zlength (Int × Int)) (students)))) (PreH13 : (((@Zlength Int) (raw)) = (2 * n))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw (0 : Int)) = ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ ((Znth ((2 * i) + 1) raw (0 : Int)) = ((@Prod.snd Int Int) ((Znth i students __default))))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full a (2 * n) raw_sorted)
  ** (int64Array.full retval (n + 1) ((@repeat_Z Int) ((0 : Int)) ((n + 1))))
  ** ((( &( "total" ) )) # Ptr |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (i * 10000))))) ,
  ((( &( "prefix" ) )) # Int64 |->_)
  ** ((( &( "j" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a (2 * n) raw_sorted)
  ** (int64Array.full total (n + 1) totals)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (j < n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i)) <= «prefix»)) (PreH21 : («prefix» <= (10000 * (j - i)))) (PreH22 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH24 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "prefix" ) )) # Int64 |-> («prefix»))
  ** (int64Array.full total (n + 1) totals)
|--
  “ ((2 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * i)) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (j < n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i)) <= «prefix»)) (PreH21 : («prefix» <= (10000 * (j - i)))) (PreH22 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH24 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "prefix" ) )) # Int64 |-> («prefix»))
  ** (intArray.full a (2 * n) raw_sorted)
  ** (int64Array.full total (n + 1) totals)
|--
  “ ((2 * j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * j)) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (j < n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i)) <= «prefix»)) (PreH21 : («prefix» <= (10000 * (j - i)))) (PreH22 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH24 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "prefix" ) )) # Int64 |-> («prefix»))
  ** (intArray.full a (2 * n) raw_sorted)
  ** (int64Array.full total (n + 1) totals)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (j < n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i)) <= «prefix»)) (PreH21 : («prefix» <= (10000 * (j - i)))) (PreH22 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH24 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "prefix" ) )) # Int64 |-> («prefix»))
  ** (int64Array.full total (n + 1) totals)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_8 : Prop :=
  (
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i)) <= «prefix»)) (PreH22 : («prefix» <= (10000 * (j - i)))) (PreH23 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH25 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "prefix" ) )) # Int64 |-> («prefix»))
  ** (int64Array.full total (n + 1) totals)
|--
  “ ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))) ”
) ∨
(
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i)) <= «prefix»)) (PreH22 : («prefix» <= (10000 * (j - i)))) (PreH23 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH25 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "prefix" ) )) # Int64 |-> («prefix»))
  ** (int64Array.full total (n + 1) totals)
|--
  “ ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))) ”
)

noncomputable def solver_safety_wit_8_split_goal_1 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i)) <= «prefix»)) (PreH22 : («prefix» <= (10000 * (j - i)))) (PreH23 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH25 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "prefix" ) )) # Int64 |-> («prefix»))
  ** (int64Array.full total (n + 1) totals)
|--
  “ ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_8_split_goal_2 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i)) <= «prefix»)) (PreH22 : («prefix» <= (10000 * (j - i)))) (PreH23 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH25 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "prefix" ) )) # Int64 |-> («prefix»))
  ** (int64Array.full total (n + 1) totals)
|--
  “ ((-9223372036854775808) <= («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i)) <= «prefix»)) (PreH22 : («prefix» <= (10000 * (j - i)))) (PreH23 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH25 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "prefix" ) )) # Int64 |-> («prefix»))
  ** (int64Array.full total (n + 1) totals)
|--
  “ (((2 * j) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * j) + 1)) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i)) <= «prefix»)) (PreH22 : («prefix» <= (10000 * (j - i)))) (PreH23 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH25 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "prefix" ) )) # Int64 |-> («prefix»))
  ** (int64Array.full total (n + 1) totals)
|--
  “ ((2 * j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * j)) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i)) <= «prefix»)) (PreH22 : («prefix» <= (10000 * (j - i)))) (PreH23 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH25 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "prefix" ) )) # Int64 |-> («prefix»))
  ** (int64Array.full total (n + 1) totals)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i)) <= «prefix»)) (PreH22 : («prefix» <= (10000 * (j - i)))) (PreH23 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH25 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "prefix" ) )) # Int64 |-> («prefix»))
  ** (int64Array.full total (n + 1) totals)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i)) <= «prefix»)) (PreH22 : («prefix» <= (10000 * (j - i)))) (PreH23 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH25 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "prefix" ) )) # Int64 |-> ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))))
  ** (int64Array.full total (n + 1) totals)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_14 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i)) <= «prefix»)) (PreH22 : («prefix» <= (10000 * (j - i)))) (PreH23 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH25 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
  ** ((( &( "prefix" ) )) # Int64 |-> ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))))
  ** (int64Array.full total (n + 1) totals)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_15 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) > (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
  ** ((( &( "prefix" ) )) # Int64 |-> ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))))
  ** (int64Array.full total (n + 1) totals)
|--
  “ (((j + 1) - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((j + 1) - i)) ”

noncomputable def solver_safety_wit_16 : Prop :=
  (
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) > (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (int64Array.full total (n + 1) totals)
  ** (intArray.full a (2 * n) raw_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
  ** ((( &( "prefix" ) )) # Int64 |-> ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))))
|--
  “ (((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) ”
) ∨
(
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) > (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (int64Array.full total (n + 1) totals)
  ** (intArray.full a (2 * n) raw_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
  ** ((( &( "prefix" ) )) # Int64 |-> ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))))
|--
  “ (((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) ”
)

noncomputable def solver_safety_wit_16_split_goal_1 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) > (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (int64Array.full total (n + 1) totals)
  ** (intArray.full a (2 * n) raw_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
  ** ((( &( "prefix" ) )) # Int64 |-> ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))))
|--
  “ (((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_16_split_goal_2 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) > (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (int64Array.full total (n + 1) totals)
  ** (intArray.full a (2 * n) raw_sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
  ** ((( &( "prefix" ) )) # Int64 |-> ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))))
|--
  “ ((-9223372036854775808) <= ((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) ”

noncomputable def solver_safety_wit_17 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (i * 10000))))) ,
  ((( &( "answer" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** (intArray.full a (2 * n) raw_sorted)
  ** (int64Array.full total (n + 1) totals)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_18 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (i * 10000))))) ,
  ((( &( "k" ) )) # Int |->_)
  ** ((( &( "answer" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** (intArray.full a (2 * n) raw_sorted)
  ** (int64Array.full total (n + 1) totals)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth k totals (0 : Int)) > answer)) (PreH2 : (k <= n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (n * 10000))) (PreH21 : (CompetitionOuterState sorted n totals)) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH23 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  (int64Array.full total (n + 1) totals)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "answer" ) )) # Int64 |-> ((Znth k totals (0 : Int))))
  ** (intArray.full a (2 * n) raw_sorted)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_20 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth k totals (0 : Int)) <= answer)) (PreH2 : (k <= n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (n * 10000))) (PreH21 : (CompetitionOuterState sorted n totals)) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH23 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  (int64Array.full total (n + 1) totals)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "total" ) )) # Ptr |-> (total))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (intArray.full a (2 * n) raw_sorted)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (retval : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (Permutation students sorted)) (PreH2 : (CandidatesSorted sorted)) (PreH3 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH4 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth i sorted __default)))) ∧ ((Znth ((2 * i) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth i sorted __default))))))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (1 <= ((@Zlength (Int × Int)) (students)))) (PreH8 : (((@Zlength (Int × Int)) (students)) <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ (((@Prod.fst Int Int) ((Znth i students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth i students __default)))) ∧ (((@Prod.snd Int Int) ((Znth i students __default))) <= 10000))))) (PreH12 : (n = ((@Zlength (Int × Int)) (students)))) (PreH13 : (((@Zlength Int) (raw)) = (2 * n))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw (0 : Int)) = ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ ((Znth ((2 * i) + 1) raw (0 : Int)) = ((@Prod.snd Int Int) ((Znth i students __default))))))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** (int64Array.full retval (n + 1) ((@repeat_Z Int) ((0 : Int)) ((n + 1))))
|--
  EX sorted_2 : (List (Int × Int)), EX raw_sorted_2 : (List Int), EX totals : (List Int),
  “ (retval ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted_2) ” &&
  “ (CandidatesSorted sorted_2) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted_2)) = (2 * n)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted_2 __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted_2 __default)))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted_2 __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted_2 __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted_2 __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted_2 __default))) <= 10000)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (CompetitionOuterState sorted_2 (0 : Int) totals) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= ((0 : Int) * 10000)))) ”
  &&  (intArray.full a (2 * n) raw_sorted_2)
  ** (int64Array.full retval (n + 1) totals)
) ∨
(
forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (retval : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (Permutation students sorted)) (PreH2 : (CandidatesSorted sorted)) (PreH3 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH4 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth i sorted __default)))) ∧ ((Znth ((2 * i) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth i sorted __default))))))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (1 <= ((@Zlength (Int × Int)) (students)))) (PreH8 : (((@Zlength (Int × Int)) (students)) <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ (((@Prod.fst Int Int) ((Znth i students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth i students __default)))) ∧ (((@Prod.snd Int Int) ((Znth i students __default))) <= 10000))))) (PreH12 : (n = ((@Zlength (Int × Int)) (students)))) (PreH13 : (((@Zlength Int) (raw)) = (2 * n))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw (0 : Int)) = ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ ((Znth ((2 * i) + 1) raw (0 : Int)) = ((@Prod.snd Int Int) ((Znth i students __default))))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= ((@Zlength (Int × Int)) (sorted)))) -> (((0 : Int) <= (Znth k ((@repeat_Z Int) ((0 : Int)) ((((@Zlength (Int × Int)) (sorted)) + 1))) (0 : Int))) ∧ ((Znth k ((@repeat_Z Int) ((0 : Int)) ((((@Zlength (Int × Int)) (sorted)) + 1))) (0 : Int)) <= ((0 : Int) * 10000)))) ” &&
  “ (CompetitionOuterState sorted (0 : Int) ((@repeat_Z Int) ((0 : Int)) ((n + 1)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (sorted)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (sorted)))) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default)))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (sorted)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (retval : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (Permutation students sorted)) (PreH2 : (CandidatesSorted sorted)) (PreH3 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH4 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth i sorted __default)))) ∧ ((Znth ((2 * i) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth i sorted __default))))))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (1 <= ((@Zlength (Int × Int)) (students)))) (PreH8 : (((@Zlength (Int × Int)) (students)) <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ (((@Prod.fst Int Int) ((Znth i students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth i students __default)))) ∧ (((@Prod.snd Int Int) ((Znth i students __default))) <= 10000))))) (PreH12 : (n = ((@Zlength (Int × Int)) (students)))) (PreH13 : (((@Zlength Int) (raw)) = (2 * n))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw (0 : Int)) = ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ ((Znth ((2 * i) + 1) raw (0 : Int)) = ((@Prod.snd Int Int) ((Znth i students __default))))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k <= ((@Zlength (Int × Int)) (sorted)))) -> (((0 : Int) <= (Znth k ((@repeat_Z Int) ((0 : Int)) ((((@Zlength (Int × Int)) (sorted)) + 1))) (0 : Int))) ∧ ((Znth k ((@repeat_Z Int) ((0 : Int)) ((((@Zlength (Int × Int)) (sorted)) + 1))) (0 : Int)) <= ((0 : Int) * 10000))))

noncomputable def solver_entail_wit_1_split_goal_2 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (retval : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (Permutation students sorted)) (PreH2 : (CandidatesSorted sorted)) (PreH3 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH4 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth i sorted __default)))) ∧ ((Znth ((2 * i) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth i sorted __default))))))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (1 <= ((@Zlength (Int × Int)) (students)))) (PreH8 : (((@Zlength (Int × Int)) (students)) <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ (((@Prod.fst Int Int) ((Znth i students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth i students __default)))) ∧ (((@Prod.snd Int Int) ((Znth i students __default))) <= 10000))))) (PreH12 : (n = ((@Zlength (Int × Int)) (students)))) (PreH13 : (((@Zlength Int) (raw)) = (2 * n))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw (0 : Int)) = ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ ((Znth ((2 * i) + 1) raw (0 : Int)) = ((@Prod.snd Int Int) ((Znth i students __default))))))) ,
  (CompetitionOuterState sorted (0 : Int) ((@repeat_Z Int) ((0 : Int)) ((n + 1))))

noncomputable def solver_entail_wit_1_split_goal_3 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (retval : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (Permutation students sorted)) (PreH2 : (CandidatesSorted sorted)) (PreH3 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH4 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth i sorted __default)))) ∧ ((Znth ((2 * i) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth i sorted __default))))))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (1 <= ((@Zlength (Int × Int)) (students)))) (PreH8 : (((@Zlength (Int × Int)) (students)) <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ (((@Prod.fst Int Int) ((Znth i students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth i students __default)))) ∧ (((@Prod.snd Int Int) ((Znth i students __default))) <= 10000))))) (PreH12 : (n = ((@Zlength (Int × Int)) (students)))) (PreH13 : (((@Zlength Int) (raw)) = (2 * n))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw (0 : Int)) = ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ ((Znth ((2 * i) + 1) raw (0 : Int)) = ((@Prod.snd Int Int) ((Znth i students __default))))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (sorted)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))

noncomputable def solver_entail_wit_1_split_goal_4 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (retval : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (Permutation students sorted)) (PreH2 : (CandidatesSorted sorted)) (PreH3 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH4 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth i sorted __default)))) ∧ ((Znth ((2 * i) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth i sorted __default))))))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (1 <= ((@Zlength (Int × Int)) (students)))) (PreH8 : (((@Zlength (Int × Int)) (students)) <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ (((@Prod.fst Int Int) ((Znth i students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth i students __default)))) ∧ (((@Prod.snd Int Int) ((Znth i students __default))) <= 10000))))) (PreH12 : (n = ((@Zlength (Int × Int)) (students)))) (PreH13 : (((@Zlength Int) (raw)) = (2 * n))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw (0 : Int)) = ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ ((Znth ((2 * i) + 1) raw (0 : Int)) = ((@Prod.snd Int Int) ((Znth i students __default))))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (sorted)))) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))

noncomputable def solver_entail_wit_1_split_goal_5 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (retval : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (Permutation students sorted)) (PreH2 : (CandidatesSorted sorted)) (PreH3 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH4 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth i sorted __default)))) ∧ ((Znth ((2 * i) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth i sorted __default))))))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : (1 <= ((@Zlength (Int × Int)) (students)))) (PreH8 : (((@Zlength (Int × Int)) (students)) <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ (((@Prod.fst Int Int) ((Znth i students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth i students __default)))) ∧ (((@Prod.snd Int Int) ((Znth i students __default))) <= 10000))))) (PreH12 : (n = ((@Zlength (Int × Int)) (students)))) (PreH13 : (((@Zlength Int) (raw)) = (2 * n))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw (0 : Int)) = ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ ((Znth ((2 * i) + 1) raw (0 : Int)) = ((@Prod.snd Int Int) ((Znth i students __default))))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (sorted)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))

noncomputable def solver_entail_wit_2 : Prop :=
  (
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (i * 10000))))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** (int64Array.full total (n + 1) totals)
|--
  EX sorted_2 : (List (Int × Int)), EX raw_sorted_2 : (List Int), EX totals_2 : (List Int),
  “ (total ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted_2) ” &&
  “ (CandidatesSorted sorted_2) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted_2)) = (2 * n)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted_2 __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted_2 __default)))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted_2 __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted_2 __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted_2 __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted_2 __default))) <= 10000)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= i) ” &&
  “ (i <= n) ” &&
  “ (((-10000) * (i - i)) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (10000 * (i - i))) ” &&
  “ (CompetitionInnerState sorted_2 i i (0 : Int) totals_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals_2 (0 : Int))) ∧ ((Znth k totals_2 (0 : Int)) <= (i * 10000)))) ” &&
  “ forall (k : Int), ((((i - i) < k) ∧ (k <= n)) -> ((Znth k totals_2 (0 : Int)) <= (i * 10000))) ”
  &&  (intArray.full a (2 * n) raw_sorted_2)
  ** (int64Array.full total (n + 1) totals_2)
) ∨
(
forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (i * 10000))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((i - i) < k) ∧ (k <= ((@Zlength (Int × Int)) (students)))) -> ((Znth k totals (0 : Int)) <= (i * 10000))) ” &&
  “ (CompetitionInnerState students i i (0 : Int) totals) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k students __default)))))) ” &&
  “ (CandidatesSorted students) ” &&
  “ (Permutation students students) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (i * 10000))))) ,
  forall (k : Int), ((((i - i) < k) ∧ (k <= ((@Zlength (Int × Int)) (students)))) -> ((Znth k totals (0 : Int)) <= (i * 10000)))

noncomputable def solver_entail_wit_2_split_goal_2 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (i * 10000))))) ,
  (CompetitionInnerState students i i (0 : Int) totals)

noncomputable def solver_entail_wit_2_split_goal_3 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (i * 10000))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))

noncomputable def solver_entail_wit_2_split_goal_4 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (i * 10000))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k students __default))))))

noncomputable def solver_entail_wit_2_split_goal_5 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (i * 10000))))) ,
  (CandidatesSorted students)

noncomputable def solver_entail_wit_2_split_goal_6 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i < n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (i * 10000))))) ,
  (Permutation students students)

noncomputable def solver_entail_wit_3_1 : Prop :=
  (
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) > (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (int64Array.full total (n + 1) ((@replace_Znth Int) (((j + 1) - i)) (((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) (totals)))
  ** (intArray.full a (2 * n) raw_sorted)
|--
  EX sorted_2 : (List (Int × Int)), EX raw_sorted_2 : (List Int), EX totals_2 : (List Int),
  “ (total ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted_2) ” &&
  “ (CandidatesSorted sorted_2) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted_2)) = (2 * n)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted_2 __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted_2 __default)))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted_2 __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted_2 __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted_2 __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted_2 __default))) <= 10000)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ (((-10000) * ((j + 1) - i)) <= («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))) ” &&
  “ ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= (10000 * ((j + 1) - i))) ” &&
  “ (CompetitionInnerState sorted_2 i (j + 1) («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) totals_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals_2 (0 : Int))) ∧ ((Znth k totals_2 (0 : Int)) <= ((j + 1) * 10000)))) ” &&
  “ forall (k : Int), (((((j + 1) - i) < k) ∧ (k <= n)) -> ((Znth k totals_2 (0 : Int)) <= (i * 10000))) ”
  &&  (intArray.full a (2 * n) raw_sorted_2)
  ** (int64Array.full total (n + 1) totals_2)
) ∨
(
forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) > (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  TT && emp 
|--
  “ forall (k : Int), (((((j + 1) - i) < k) ∧ (k <= ((@Zlength (Int × Int)) (students)))) -> ((Znth k ((@replace_Znth Int) (((j + 1) - i)) (((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) (totals)) (0 : Int)) <= (i * 10000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= ((@Zlength (Int × Int)) (students)))) -> (((0 : Int) <= (Znth k ((@replace_Znth Int) (((j + 1) - i)) (((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) (totals)) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) (((j + 1) - i)) (((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) (totals)) (0 : Int)) <= ((j + 1) * 10000)))) ” &&
  “ (CompetitionInnerState students i (j + 1) («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) ((@replace_Znth Int) (((j + 1) - i)) (((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) (totals))) ” &&
  “ ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= (10000 * ((j + 1) - i))) ” &&
  “ (((-10000) * ((j + 1) - i)) <= («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k students __default)))))) ” &&
  “ (CandidatesSorted students) ” &&
  “ (Permutation students students) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_1_split_goal_1 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) > (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  forall (k : Int), (((((j + 1) - i) < k) ∧ (k <= ((@Zlength (Int × Int)) (students)))) -> ((Znth k ((@replace_Znth Int) (((j + 1) - i)) (((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) (totals)) (0 : Int)) <= (i * 10000)))

noncomputable def solver_entail_wit_3_1_split_goal_2 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) > (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k <= ((@Zlength (Int × Int)) (students)))) -> (((0 : Int) <= (Znth k ((@replace_Znth Int) (((j + 1) - i)) (((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) (totals)) (0 : Int))) ∧ ((Znth k ((@replace_Znth Int) (((j + 1) - i)) (((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) (totals)) (0 : Int)) <= ((j + 1) * 10000))))

noncomputable def solver_entail_wit_3_1_split_goal_3 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) > (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (CompetitionInnerState students i (j + 1) («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) ((@replace_Znth Int) (((j + 1) - i)) (((Znth ((j + 1) - i) totals (0 : Int)) + («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))) (totals)))

noncomputable def solver_entail_wit_3_1_split_goal_4 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) > (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= (10000 * ((j + 1) - i)))

noncomputable def solver_entail_wit_3_1_split_goal_5 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) > (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (((-10000) * ((j + 1) - i)) <= («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))

noncomputable def solver_entail_wit_3_1_split_goal_6 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) > (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))

noncomputable def solver_entail_wit_3_1_split_goal_7 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) > (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k students __default))))))

noncomputable def solver_entail_wit_3_1_split_goal_8 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) > (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (CandidatesSorted students)

noncomputable def solver_entail_wit_3_1_split_goal_9 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) > (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (Permutation students students)

noncomputable def solver_entail_wit_3_2 : Prop :=
  (
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** (int64Array.full total (n + 1) totals)
|--
  EX sorted_2 : (List (Int × Int)), EX raw_sorted_2 : (List Int), EX totals_2 : (List Int),
  “ (total ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted_2) ” &&
  “ (CandidatesSorted sorted_2) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted_2)) = (2 * n)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted_2 __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted_2 __default)))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted_2 __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted_2 __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted_2 __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted_2 __default))) <= 10000)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ (((-10000) * ((j + 1) - i)) <= («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))) ” &&
  “ ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= (10000 * ((j + 1) - i))) ” &&
  “ (CompetitionInnerState sorted_2 i (j + 1) («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) totals_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals_2 (0 : Int))) ∧ ((Znth k totals_2 (0 : Int)) <= ((j + 1) * 10000)))) ” &&
  “ forall (k : Int), (((((j + 1) - i) < k) ∧ (k <= n)) -> ((Znth k totals_2 (0 : Int)) <= (i * 10000))) ”
  &&  (intArray.full a (2 * n) raw_sorted_2)
  ** (int64Array.full total (n + 1) totals_2)
) ∨
(
forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  TT && emp 
|--
  “ forall (k : Int), (((((j + 1) - i) < k) ∧ (k <= ((@Zlength (Int × Int)) (students)))) -> ((Znth k totals (0 : Int)) <= (i * 10000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= ((@Zlength (Int × Int)) (students)))) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= ((j + 1) * 10000)))) ” &&
  “ (CompetitionInnerState students i (j + 1) («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) totals) ” &&
  “ (((-10000) * ((j + 1) - i)) <= («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k students __default)))))) ” &&
  “ (CandidatesSorted students) ” &&
  “ (Permutation students students) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_2_split_goal_1 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  forall (k : Int), (((((j + 1) - i) < k) ∧ (k <= ((@Zlength (Int × Int)) (students)))) -> ((Znth k totals (0 : Int)) <= (i * 10000)))

noncomputable def solver_entail_wit_3_2_split_goal_2 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k <= ((@Zlength (Int × Int)) (students)))) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= ((j + 1) * 10000))))

noncomputable def solver_entail_wit_3_2_split_goal_3 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (CompetitionInnerState students i (j + 1) («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) totals)

noncomputable def solver_entail_wit_3_2_split_goal_4 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (((-10000) * ((j + 1) - i)) <= («prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))))

noncomputable def solver_entail_wit_3_2_split_goal_5 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))

noncomputable def solver_entail_wit_3_2_split_goal_6 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k students __default))))))

noncomputable def solver_entail_wit_3_2_split_goal_7 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (CandidatesSorted students)

noncomputable def solver_entail_wit_3_2_split_goal_8 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) <= (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (Permutation students students)

noncomputable def solver_entail_wit_4_1 : Prop :=
  (
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (j >= n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i)) <= «prefix»)) (PreH21 : («prefix» <= (10000 * (j - i)))) (PreH22 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH24 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** (int64Array.full total (n + 1) totals)
|--
  EX sorted_2 : (List (Int × Int)), EX raw_sorted_2 : (List Int), EX totals_2 : (List Int),
  “ (total ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted_2) ” &&
  “ (CandidatesSorted sorted_2) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted_2)) = (2 * n)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted_2 __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted_2 __default)))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted_2 __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted_2 __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted_2 __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted_2 __default))) <= 10000)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ (CompetitionOuterState sorted_2 j totals_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals_2 (0 : Int))) ∧ ((Znth k totals_2 (0 : Int)) <= (j * 10000)))) ”
  &&  (intArray.full a (2 * n) raw_sorted_2)
  ** (int64Array.full total (n + 1) totals_2)
) ∨
(
forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (j >= n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i)) <= «prefix»)) (PreH21 : («prefix» <= (10000 * (j - i)))) (PreH22 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH24 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  TT && emp 
|--
  “ (CompetitionOuterState students j totals) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k students __default)))))) ” &&
  “ (CandidatesSorted students) ” &&
  “ (Permutation students students) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_1_split_goal_1 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (j >= n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i)) <= «prefix»)) (PreH21 : («prefix» <= (10000 * (j - i)))) (PreH22 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH24 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (CompetitionOuterState students j totals)

noncomputable def solver_entail_wit_4_1_split_goal_2 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (j >= n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i)) <= «prefix»)) (PreH21 : («prefix» <= (10000 * (j - i)))) (PreH22 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH24 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))

noncomputable def solver_entail_wit_4_1_split_goal_3 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (j >= n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i)) <= «prefix»)) (PreH21 : («prefix» <= (10000 * (j - i)))) (PreH22 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH24 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k students __default))))))

noncomputable def solver_entail_wit_4_1_split_goal_4 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (j >= n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i)) <= «prefix»)) (PreH21 : («prefix» <= (10000 * (j - i)))) (PreH22 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH24 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (CandidatesSorted students)

noncomputable def solver_entail_wit_4_1_split_goal_5 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (j >= n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i)) <= «prefix»)) (PreH21 : («prefix» <= (10000 * (j - i)))) (PreH22 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH24 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (Permutation students students)

noncomputable def solver_entail_wit_4_2 : Prop :=
  (
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (2 * j) raw_sorted (0 : Int)) ≠ (Znth (2 * i) raw_sorted (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i)) <= «prefix»)) (PreH22 : («prefix» <= (10000 * (j - i)))) (PreH23 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH25 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** (int64Array.full total (n + 1) totals)
|--
  EX sorted_2 : (List (Int × Int)), EX raw_sorted_2 : (List Int), EX totals_2 : (List Int),
  “ (total ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted_2) ” &&
  “ (CandidatesSorted sorted_2) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted_2)) = (2 * n)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted_2 __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted_2 __default)))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted_2 __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted_2 __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted_2 __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted_2 __default))) <= 10000)))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= n) ” &&
  “ (CompetitionOuterState sorted_2 j totals_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals_2 (0 : Int))) ∧ ((Znth k totals_2 (0 : Int)) <= (j * 10000)))) ”
  &&  (intArray.full a (2 * n) raw_sorted_2)
  ** (int64Array.full total (n + 1) totals_2)
) ∨
(
forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (2 * j) raw_sorted (0 : Int)) ≠ (Znth (2 * i) raw_sorted (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i)) <= «prefix»)) (PreH22 : («prefix» <= (10000 * (j - i)))) (PreH23 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH25 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  TT && emp 
|--
  “ (CompetitionOuterState students j totals) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k students __default)))))) ” &&
  “ (CandidatesSorted students) ” &&
  “ (Permutation students students) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_2_split_goal_1 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (2 * j) raw_sorted (0 : Int)) ≠ (Znth (2 * i) raw_sorted (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i)) <= «prefix»)) (PreH22 : («prefix» <= (10000 * (j - i)))) (PreH23 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH25 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (CompetitionOuterState students j totals)

noncomputable def solver_entail_wit_4_2_split_goal_2 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (2 * j) raw_sorted (0 : Int)) ≠ (Znth (2 * i) raw_sorted (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i)) <= «prefix»)) (PreH22 : («prefix» <= (10000 * (j - i)))) (PreH23 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH25 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))

noncomputable def solver_entail_wit_4_2_split_goal_3 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (2 * j) raw_sorted (0 : Int)) ≠ (Znth (2 * i) raw_sorted (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i)) <= «prefix»)) (PreH22 : («prefix» <= (10000 * (j - i)))) (PreH23 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH25 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k students __default))))))

noncomputable def solver_entail_wit_4_2_split_goal_4 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (2 * j) raw_sorted (0 : Int)) ≠ (Znth (2 * i) raw_sorted (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i)) <= «prefix»)) (PreH22 : («prefix» <= (10000 * (j - i)))) (PreH23 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH25 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (CandidatesSorted students)

noncomputable def solver_entail_wit_4_2_split_goal_5 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (2 * j) raw_sorted (0 : Int)) ≠ (Znth (2 * i) raw_sorted (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i)) <= «prefix»)) (PreH22 : («prefix» <= (10000 * (j - i)))) (PreH23 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH25 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (Permutation students students)

noncomputable def solver_entail_wit_5 : Prop :=
  (
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (i * 10000))))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** (int64Array.full total (n + 1) totals)
|--
  EX sorted_2 : (List (Int × Int)), EX raw_sorted_2 : (List Int), EX totals_2 : (List Int),
  “ (total ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted_2) ” &&
  “ (CandidatesSorted sorted_2) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted_2)) = (2 * n)) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted_2 __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted_2 __default)))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted_2 __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted_2 __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted_2 __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted_2 __default))) <= 10000)))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n * 10000)) ” &&
  “ (CompetitionOuterState sorted_2 n totals_2) ” &&
  “ (CompetitionAnswerPrefix totals_2 n (1 - 1) (0 : Int)) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals_2 (0 : Int))) ∧ ((Znth p totals_2 (0 : Int)) <= (n * 10000)))) ”
  &&  (intArray.full a (2 * n) raw_sorted_2)
  ** (int64Array.full total (n + 1) totals_2)
) ∨
(
forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (i * 10000))))) ,
  TT && emp 
|--
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p <= ((@Zlength (Int × Int)) (students)))) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (((@Zlength (Int × Int)) (students)) * 10000)))) ” &&
  “ (CompetitionAnswerPrefix totals n (1 - 1) (0 : Int)) ” &&
  “ (CompetitionOuterState students n totals) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000)))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p students __default)))))) ” &&
  “ (CandidatesSorted students) ” &&
  “ (Permutation students students) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (i * 10000))))) ,
  forall (p : Int), ((((0 : Int) <= p) ∧ (p <= ((@Zlength (Int × Int)) (students)))) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (((@Zlength (Int × Int)) (students)) * 10000))))

noncomputable def solver_entail_wit_5_split_goal_2 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (i * 10000))))) ,
  (CompetitionAnswerPrefix totals n (1 - 1) (0 : Int))

noncomputable def solver_entail_wit_5_split_goal_3 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (i * 10000))))) ,
  (CompetitionOuterState students n totals)

noncomputable def solver_entail_wit_5_split_goal_4 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (i * 10000))))) ,
  forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))

noncomputable def solver_entail_wit_5_split_goal_5 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (i * 10000))))) ,
  forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p students __default))))))

noncomputable def solver_entail_wit_5_split_goal_6 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (i * 10000))))) ,
  (CandidatesSorted students)

noncomputable def solver_entail_wit_5_split_goal_7 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (i >= n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (i * 10000))))) ,
  (Permutation students students)

noncomputable def solver_entail_wit_6_1 : Prop :=
  (
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth k totals (0 : Int)) > answer)) (PreH2 : (k <= n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (n * 10000))) (PreH21 : (CompetitionOuterState sorted n totals)) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH23 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  (int64Array.full total (n + 1) totals)
  ** (intArray.full a (2 * n) raw_sorted)
|--
  EX sorted_2 : (List (Int × Int)), EX raw_sorted_2 : (List Int), EX totals_2 : (List Int),
  “ (total ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted_2) ” &&
  “ (CandidatesSorted sorted_2) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted_2)) = (2 * n)) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted_2 __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted_2 __default)))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted_2 __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted_2 __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted_2 __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted_2 __default))) <= 10000)))) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= (Znth k totals (0 : Int))) ” &&
  “ ((Znth k totals (0 : Int)) <= (n * 10000)) ” &&
  “ (CompetitionOuterState sorted_2 n totals_2) ” &&
  “ (CompetitionAnswerPrefix totals_2 n ((k + 1) - 1) (Znth k totals (0 : Int))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals_2 (0 : Int))) ∧ ((Znth p totals_2 (0 : Int)) <= (n * 10000)))) ”
  &&  (intArray.full a (2 * n) raw_sorted_2)
  ** (int64Array.full total (n + 1) totals_2)
) ∨
(
forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth k totals (0 : Int)) > answer)) (PreH2 : (k <= n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (n * 10000))) (PreH21 : (CompetitionOuterState sorted n totals)) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH23 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  TT && emp 
|--
  “ (CompetitionAnswerPrefix totals n ((k + 1) - 1) (Znth k totals (0 : Int))) ” &&
  “ (CompetitionOuterState students n totals) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000)))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p students __default)))))) ” &&
  “ (CandidatesSorted students) ” &&
  “ (Permutation students students) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_1_split_goal_1 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth k totals (0 : Int)) > answer)) (PreH2 : (k <= n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (n * 10000))) (PreH21 : (CompetitionOuterState sorted n totals)) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH23 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  (CompetitionAnswerPrefix totals n ((k + 1) - 1) (Znth k totals (0 : Int)))

noncomputable def solver_entail_wit_6_1_split_goal_2 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth k totals (0 : Int)) > answer)) (PreH2 : (k <= n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (n * 10000))) (PreH21 : (CompetitionOuterState sorted n totals)) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH23 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  (CompetitionOuterState students n totals)

noncomputable def solver_entail_wit_6_1_split_goal_3 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth k totals (0 : Int)) > answer)) (PreH2 : (k <= n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (n * 10000))) (PreH21 : (CompetitionOuterState sorted n totals)) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH23 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))

noncomputable def solver_entail_wit_6_1_split_goal_4 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth k totals (0 : Int)) > answer)) (PreH2 : (k <= n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (n * 10000))) (PreH21 : (CompetitionOuterState sorted n totals)) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH23 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p students __default))))))

noncomputable def solver_entail_wit_6_1_split_goal_5 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth k totals (0 : Int)) > answer)) (PreH2 : (k <= n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (n * 10000))) (PreH21 : (CompetitionOuterState sorted n totals)) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH23 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  (CandidatesSorted students)

noncomputable def solver_entail_wit_6_1_split_goal_6 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth k totals (0 : Int)) > answer)) (PreH2 : (k <= n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (n * 10000))) (PreH21 : (CompetitionOuterState sorted n totals)) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH23 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  (Permutation students students)

noncomputable def solver_entail_wit_6_2 : Prop :=
  (
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth k totals (0 : Int)) <= answer)) (PreH2 : (k <= n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (n * 10000))) (PreH21 : (CompetitionOuterState sorted n totals)) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH23 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  (int64Array.full total (n + 1) totals)
  ** (intArray.full a (2 * n) raw_sorted)
|--
  EX sorted_2 : (List (Int × Int)), EX raw_sorted_2 : (List Int), EX totals_2 : (List Int),
  “ (total ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted_2) ” &&
  “ (CandidatesSorted sorted_2) ” &&
  “ (((@Zlength (Int × Int)) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted_2)) = (2 * n)) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted_2 __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted_2 __default)))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted_2 __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted_2 __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted_2 __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted_2 __default))) <= 10000)))) ” &&
  “ (1 <= (k + 1)) ” &&
  “ ((k + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (n * 10000)) ” &&
  “ (CompetitionOuterState sorted_2 n totals_2) ” &&
  “ (CompetitionAnswerPrefix totals_2 n ((k + 1) - 1) answer) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals_2 (0 : Int))) ∧ ((Znth p totals_2 (0 : Int)) <= (n * 10000)))) ”
  &&  (intArray.full a (2 * n) raw_sorted_2)
  ** (int64Array.full total (n + 1) totals_2)
) ∨
(
forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth k totals (0 : Int)) <= answer)) (PreH2 : (k <= n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (n * 10000))) (PreH21 : (CompetitionOuterState sorted n totals)) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH23 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  TT && emp 
|--
  “ (CompetitionAnswerPrefix totals n ((k + 1) - 1) answer) ” &&
  “ (CompetitionOuterState students n totals) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000)))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p students __default)))))) ” &&
  “ (CandidatesSorted students) ” &&
  “ (Permutation students students) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_2_split_goal_1 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth k totals (0 : Int)) <= answer)) (PreH2 : (k <= n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (n * 10000))) (PreH21 : (CompetitionOuterState sorted n totals)) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH23 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  (CompetitionAnswerPrefix totals n ((k + 1) - 1) answer)

noncomputable def solver_entail_wit_6_2_split_goal_2 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth k totals (0 : Int)) <= answer)) (PreH2 : (k <= n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (n * 10000))) (PreH21 : (CompetitionOuterState sorted n totals)) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH23 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  (CompetitionOuterState students n totals)

noncomputable def solver_entail_wit_6_2_split_goal_3 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth k totals (0 : Int)) <= answer)) (PreH2 : (k <= n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (n * 10000))) (PreH21 : (CompetitionOuterState sorted n totals)) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH23 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))

noncomputable def solver_entail_wit_6_2_split_goal_4 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth k totals (0 : Int)) <= answer)) (PreH2 : (k <= n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (n * 10000))) (PreH21 : (CompetitionOuterState sorted n totals)) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH23 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p students __default))))))

noncomputable def solver_entail_wit_6_2_split_goal_5 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth k totals (0 : Int)) <= answer)) (PreH2 : (k <= n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (n * 10000))) (PreH21 : (CompetitionOuterState sorted n totals)) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH23 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  (CandidatesSorted students)

noncomputable def solver_entail_wit_6_2_split_goal_6 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth k totals (0 : Int)) <= answer)) (PreH2 : (k <= n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (n * 10000))) (PreH21 : (CompetitionOuterState sorted n totals)) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH23 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  (Permutation students students)

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (k > n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH16 : (1 <= k)) (PreH17 : (k <= (n + 1))) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer <= (n * 10000))) (PreH20 : (CompetitionOuterState sorted n totals)) (PreH21 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH22 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  (intArray.full a (2 * n) raw_sorted)
|--
  EX students_after : (List (Int × Int)), EX raw_after : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_lib.Spec  m students answer) ” &&
  “ (Permutation students students_after) ” &&
  “ (((@Zlength Int) (raw_after)) = (2 * n)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw_after (0 : Int)) = ((@Prod.fst Int Int) ((Znth i students_after __default)))) ∧ ((Znth ((2 * i) + 1) raw_after (0 : Int)) = ((@Prod.snd Int Int) ((Znth i students_after __default)))))) ”
  &&  (intArray.full a (2 * n) raw_after)
) ∨
(
forall (students : (List (Int × Int))) (raw : (List Int)) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (k > n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH16 : (1 <= k)) (PreH17 : (k <= (n + 1))) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer <= (n * 10000))) (PreH20 : (CompetitionOuterState sorted n totals)) (PreH21 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH22 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  TT && emp 
|--
  EX students_after : (List (Int × Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_lib.Spec  m students answer) ” &&
  “ (Permutation students students_after) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (students)))) -> (((Znth (2 * i) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth i students_after __default)))) ∧ ((Znth ((2 * i) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth i students_after __default)))))) ”
  &&  emp
)

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (1 <= ((@Zlength (Int × Int)) (students)))) (PreH2 : (((@Zlength (Int × Int)) (students)) <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ (((@Prod.fst Int Int) ((Znth i students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth i students __default)))) ∧ (((@Prod.snd Int Int) ((Znth i students __default))) <= 10000))))) (PreH6 : (n = ((@Zlength (Int × Int)) (students)))) (PreH7 : (((@Zlength Int) (raw)) = (2 * n))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw (0 : Int)) = ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ ((Znth ((2 * i) + 1) raw (0 : Int)) = ((@Prod.snd Int Int) ((Znth i students __default))))))) ,
  (intArray.full a (2 * n) raw)
|--
  “ ((0 : Int) <= (n + 1)) ” &&
  “ ((n + 1) = (n + 1)) ” &&
  “ (sizeof(INT64) = sizeof(INT64)) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength (Int × Int)) (students)) <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ (((@Prod.fst Int Int) ((Znth i students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth i students __default)))) ∧ (((@Prod.snd Int Int) ((Znth i students __default))) <= 10000)))) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw (0 : Int)) = ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ ((Znth ((2 * i) + 1) raw (0 : Int)) = ((@Prod.snd Int Int) ((Znth i students __default)))))) ”
  &&  (intArray.full a (2 * n) raw)

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= ((@Zlength (Int × Int)) (students)))) (PreH3 : (((@Zlength (Int × Int)) (students)) <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ (((@Prod.fst Int Int) ((Znth i students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth i students __default)))) ∧ (((@Prod.snd Int Int) ((Znth i students __default))) <= 10000))))) (PreH7 : (n = ((@Zlength (Int × Int)) (students)))) (PreH8 : (((@Zlength Int) (raw)) = (2 * n))) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw (0 : Int)) = ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ ((Znth ((2 * i) + 1) raw (0 : Int)) = ((@Prod.snd Int Int) ((Znth i students __default))))))) ,
  (int64Array.full retval (n + 1) ((@repeat_Z Int) ((0 : Int)) ((n + 1))))
  ** (intArray.full a (2 * n) raw)
|--
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw (0 : Int)) = ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ ((Znth ((2 * i) + 1) raw (0 : Int)) = ((@Prod.snd Int Int) ((Znth i students __default)))))) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength (Int × Int)) (students)) <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (students)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ (((@Prod.fst Int Int) ((Znth i students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth i students __default)))) ∧ (((@Prod.snd Int Int) ((Znth i students __default))) <= 10000)))) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth (2 * i) raw (0 : Int)) = ((@Prod.fst Int Int) ((Znth i students __default)))) ∧ ((Znth ((2 * i) + 1) raw (0 : Int)) = ((@Prod.snd Int Int) ((Znth i students __default)))))) ”
  &&  (intArray.full a (2 * n) raw)
  ** (int64Array.full retval (n + 1) ((@repeat_Z Int) ((0 : Int)) ((n + 1))))

noncomputable def solver_partial_solve_wit_3 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (j < n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i)) <= «prefix»)) (PreH21 : («prefix» <= (10000 * (j - i)))) (PreH22 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH24 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** (int64Array.full total (n + 1) totals)
|--
  “ (j < n) ” &&
  “ (total ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted) ” &&
  “ (CandidatesSorted sorted) ” &&
  “ (((@Zlength (Int × Int)) (sorted)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted)) = (2 * n)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default)))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= j) ” &&
  “ (j <= n) ” &&
  “ (((-10000) * (j - i)) <= «prefix») ” &&
  “ («prefix» <= (10000 * (j - i))) ” &&
  “ (CompetitionInnerState sorted i j «prefix» totals) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000)))) ” &&
  “ forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000))) ”
  &&  (((a + ((2 * j) * sizeof(INT)))) # Int |-> ((Znth (2 * j) raw_sorted (0 : Int))))
  ** (intArray.missing_i a (2 * j) (0 : Int) (2 * n) raw_sorted)
  ** (int64Array.full total (n + 1) totals)

noncomputable def solver_partial_solve_wit_4 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (j < n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i)) <= «prefix»)) (PreH21 : («prefix» <= (10000 * (j - i)))) (PreH22 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH23 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH24 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** (int64Array.full total (n + 1) totals)
|--
  “ (j < n) ” &&
  “ (total ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted) ” &&
  “ (CandidatesSorted sorted) ” &&
  “ (((@Zlength (Int × Int)) (sorted)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted)) = (2 * n)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default)))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= j) ” &&
  “ (j <= n) ” &&
  “ (((-10000) * (j - i)) <= «prefix») ” &&
  “ («prefix» <= (10000 * (j - i))) ” &&
  “ (CompetitionInnerState sorted i j «prefix» totals) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000)))) ” &&
  “ forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000))) ”
  &&  (((a + ((2 * i) * sizeof(INT)))) # Int |-> ((Znth (2 * i) raw_sorted (0 : Int))))
  ** (intArray.missing_i a (2 * i) (0 : Int) (2 * n) raw_sorted)
  ** (int64Array.full total (n + 1) totals)

noncomputable def solver_partial_solve_wit_5 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH2 : (j < n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i)) <= «prefix»)) (PreH22 : («prefix» <= (10000 * (j - i)))) (PreH23 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH25 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** (int64Array.full total (n + 1) totals)
|--
  “ ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (total ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted) ” &&
  “ (CandidatesSorted sorted) ” &&
  “ (((@Zlength (Int × Int)) (sorted)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted)) = (2 * n)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default)))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= j) ” &&
  “ (j <= n) ” &&
  “ (((-10000) * (j - i)) <= «prefix») ” &&
  “ («prefix» <= (10000 * (j - i))) ” &&
  “ (CompetitionInnerState sorted i j «prefix» totals) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000)))) ” &&
  “ forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000))) ”
  &&  (((a + (((2 * j) + 1) * sizeof(INT)))) # Int |-> ((Znth ((2 * j) + 1) raw_sorted (0 : Int))))
  ** (intArray.missing_i a ((2 * j) + 1) (0 : Int) (2 * n) raw_sorted)
  ** (int64Array.full total (n + 1) totals)

noncomputable def solver_partial_solve_wit_6 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) > (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** (int64Array.full total (n + 1) totals)
|--
  “ ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) > (0 : Int)) ” &&
  “ ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (total ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted) ” &&
  “ (CandidatesSorted sorted) ” &&
  “ (((@Zlength (Int × Int)) (sorted)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted)) = (2 * n)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default)))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= j) ” &&
  “ (j <= n) ” &&
  “ (((-10000) * (j - i)) <= «prefix») ” &&
  “ («prefix» <= (10000 * (j - i))) ” &&
  “ (CompetitionInnerState sorted i j «prefix» totals) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000)))) ” &&
  “ forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000))) ”
  &&  (((total + (((j + 1) - i) * sizeof(INT64)))) # Int64 |-> ((Znth ((j + 1) - i) totals (0 : Int))))
  ** (int64Array.missing_i total ((j + 1) - i) (0 : Int) (n + 1) totals)
  ** (intArray.full a (2 * n) raw_sorted)

noncomputable def solver_partial_solve_wit_7 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (i : Int) (j : Int) («prefix» : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) > (0 : Int))) (PreH2 : ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int)))) (PreH3 : (j < n)) (PreH4 : (total ≠ (0 : Int))) (PreH5 : (n = ((@Zlength (Int × Int)) (students)))) (PreH6 : (((@Zlength Int) (raw)) = (2 * n))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000))))) (PreH12 : (Permutation students sorted)) (PreH13 : (CandidatesSorted sorted)) (PreH14 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH15 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default))))))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000))))) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i)) <= «prefix»)) (PreH23 : («prefix» <= (10000 * (j - i)))) (PreH24 : (CompetitionInnerState sorted i j «prefix» totals)) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000))))) (PreH26 : forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000)))) ,
  (int64Array.full total (n + 1) totals)
  ** (intArray.full a (2 * n) raw_sorted)
|--
  “ ((«prefix» + (Znth ((2 * j) + 1) raw_sorted (0 : Int))) > (0 : Int)) ” &&
  “ ((Znth (2 * j) raw_sorted (0 : Int)) = (Znth (2 * i) raw_sorted (0 : Int))) ” &&
  “ (j < n) ” &&
  “ (total ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k students __default)))) ∧ (((@Prod.fst Int Int) ((Znth k students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k students __default)))) ∧ (((@Prod.snd Int Int) ((Znth k students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted) ” &&
  “ (CandidatesSorted sorted) ” &&
  “ (((@Zlength (Int × Int)) (sorted)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted)) = (2 * n)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth (2 * k) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ ((Znth ((2 * k) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth k sorted __default)))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth k sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth k sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth k sorted __default))) <= 10000)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= j) ” &&
  “ (j <= n) ” &&
  “ (((-10000) * (j - i)) <= «prefix») ” &&
  “ («prefix» <= (10000 * (j - i))) ” &&
  “ (CompetitionInnerState sorted i j «prefix» totals) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k <= n)) -> (((0 : Int) <= (Znth k totals (0 : Int))) ∧ ((Znth k totals (0 : Int)) <= (j * 10000)))) ” &&
  “ forall (k : Int), ((((j - i) < k) ∧ (k <= n)) -> ((Znth k totals (0 : Int)) <= (i * 10000))) ”
  &&  (((total + (((j + 1) - i) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i total ((j + 1) - i) (0 : Int) (n + 1) totals)
  ** (intArray.full a (2 * n) raw_sorted)

noncomputable def solver_partial_solve_wit_8 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (k <= n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH16 : (1 <= k)) (PreH17 : (k <= (n + 1))) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer <= (n * 10000))) (PreH20 : (CompetitionOuterState sorted n totals)) (PreH21 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH22 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** (int64Array.full total (n + 1) totals)
|--
  “ (k <= n) ” &&
  “ (total ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted) ” &&
  “ (CandidatesSorted sorted) ” &&
  “ (((@Zlength (Int × Int)) (sorted)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted)) = (2 * n)) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default)))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000)))) ” &&
  “ (1 <= k) ” &&
  “ (k <= (n + 1)) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (n * 10000)) ” &&
  “ (CompetitionOuterState sorted n totals) ” &&
  “ (CompetitionAnswerPrefix totals n (k - 1) answer) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000)))) ”
  &&  (((total + (k * sizeof(INT64)))) # Int64 |-> ((Znth k totals (0 : Int))))
  ** (int64Array.missing_i total k (0 : Int) (n + 1) totals)
  ** (intArray.full a (2 * n) raw_sorted)

noncomputable def solver_partial_solve_wit_9 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((Znth k totals (0 : Int)) > answer)) (PreH2 : (k <= n)) (PreH3 : (total ≠ (0 : Int))) (PreH4 : (n = ((@Zlength (Int × Int)) (students)))) (PreH5 : (((@Zlength Int) (raw)) = (2 * n))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH11 : (Permutation students sorted)) (PreH12 : (CandidatesSorted sorted)) (PreH13 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH14 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH16 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (n * 10000))) (PreH21 : (CompetitionOuterState sorted n totals)) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH23 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  (int64Array.full total (n + 1) totals)
  ** (intArray.full a (2 * n) raw_sorted)
|--
  “ ((Znth k totals (0 : Int)) > answer) ” &&
  “ (k <= n) ” &&
  “ (total ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted) ” &&
  “ (CandidatesSorted sorted) ” &&
  “ (((@Zlength (Int × Int)) (sorted)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted)) = (2 * n)) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default)))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000)))) ” &&
  “ (1 <= k) ” &&
  “ (k <= (n + 1)) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (n * 10000)) ” &&
  “ (CompetitionOuterState sorted n totals) ” &&
  “ (CompetitionAnswerPrefix totals n (k - 1) answer) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000)))) ”
  &&  (((total + (k * sizeof(INT64)))) # Int64 |-> ((Znth k totals (0 : Int))))
  ** (int64Array.missing_i total k (0 : Int) (n + 1) totals)
  ** (intArray.full a (2 * n) raw_sorted)

noncomputable def solver_partial_solve_wit_10 : Prop :=
  forall (students : (List (Int × Int))) (raw : (List Int)) (a : Int) (n : Int) (m : Int) (sorted : (List (Int × Int))) (raw_sorted : (List Int)) (totals : (List Int)) (total : Int) (k : Int) (answer : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (k > n)) (PreH2 : (total ≠ (0 : Int))) (PreH3 : (n = ((@Zlength (Int × Int)) (students)))) (PreH4 : (((@Zlength Int) (raw)) = (2 * n))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000))))) (PreH10 : (Permutation students sorted)) (PreH11 : (CandidatesSorted sorted)) (PreH12 : (((@Zlength (Int × Int)) (sorted)) = n)) (PreH13 : (((@Zlength Int) (raw_sorted)) = (2 * n))) (PreH14 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default))))))) (PreH15 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000))))) (PreH16 : (1 <= k)) (PreH17 : (k <= (n + 1))) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer <= (n * 10000))) (PreH20 : (CompetitionOuterState sorted n totals)) (PreH21 : (CompetitionAnswerPrefix totals n (k - 1) answer)) (PreH22 : forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000))))) ,
  (intArray.full a (2 * n) raw_sorted)
  ** (int64Array.full total (n + 1) totals)
|--
  “ (k > n) ” &&
  “ (total ≠ (0 : Int)) ” &&
  “ (n = ((@Zlength (Int × Int)) (students))) ” &&
  “ (((@Zlength Int) (raw)) = (2 * n)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p students __default)))) ∧ (((@Prod.fst Int Int) ((Znth p students __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p students __default)))) ∧ (((@Prod.snd Int Int) ((Znth p students __default))) <= 10000)))) ” &&
  “ (Permutation students sorted) ” &&
  “ (CandidatesSorted sorted) ” &&
  “ (((@Zlength (Int × Int)) (sorted)) = n) ” &&
  “ (((@Zlength Int) (raw_sorted)) = (2 * n)) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((Znth (2 * p) raw_sorted (0 : Int)) = ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ ((Znth ((2 * p) + 1) raw_sorted (0 : Int)) = ((@Prod.snd Int Int) ((Znth p sorted __default)))))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.fst Int Int) ((Znth p sorted __default))) <= m)) ∧ (((-10000) <= ((@Prod.snd Int Int) ((Znth p sorted __default)))) ∧ (((@Prod.snd Int Int) ((Znth p sorted __default))) <= 10000)))) ” &&
  “ (1 <= k) ” &&
  “ (k <= (n + 1)) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (n * 10000)) ” &&
  “ (CompetitionOuterState sorted n totals) ” &&
  “ (CompetitionAnswerPrefix totals n (k - 1) answer) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p <= n)) -> (((0 : Int) <= (Znth p totals (0 : Int))) ∧ ((Znth p totals (0 : Int)) <= (n * 10000)))) ”
  &&  (int64Array.full total (((@Zlength (Int × Int)) (students)) + 1) totals)
  ** (intArray.full a (2 * n) raw_sorted)


structure VC_Correct : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1
  proof_of_solver_safety_wit_2 : solver_safety_wit_2
  proof_of_solver_safety_wit_3 : solver_safety_wit_3
  proof_of_solver_safety_wit_4 : solver_safety_wit_4
  proof_of_solver_safety_wit_5 : solver_safety_wit_5
  proof_of_solver_safety_wit_6 : solver_safety_wit_6
  proof_of_solver_safety_wit_7 : solver_safety_wit_7
  proof_of_solver_safety_wit_9 : solver_safety_wit_9
  proof_of_solver_safety_wit_10 : solver_safety_wit_10
  proof_of_solver_safety_wit_11 : solver_safety_wit_11
  proof_of_solver_safety_wit_12 : solver_safety_wit_12
  proof_of_solver_safety_wit_13 : solver_safety_wit_13
  proof_of_solver_safety_wit_14 : solver_safety_wit_14
  proof_of_solver_safety_wit_15 : solver_safety_wit_15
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
  proof_of_solver_safety_wit_8 : solver_safety_wit_8
  proof_of_solver_safety_wit_16 : solver_safety_wit_16
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2 : solver_entail_wit_2
  proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1
  proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2
  proof_of_solver_entail_wit_5 : solver_entail_wit_5
  proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1
  proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2
  proof_of_solver_return_wit_1 : solver_return_wit_1

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_goal
