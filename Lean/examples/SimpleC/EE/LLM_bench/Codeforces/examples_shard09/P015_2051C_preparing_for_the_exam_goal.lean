import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P015_2051C_preparing_for_the_exam_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P015_2051C_preparing_for_the_exam_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P015_2051C_preparing_for_the_exam_lib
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
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) ,
forall (PreH1 : (Pre n missing known_questions)) (PreH2 : (2 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n)))) (PreH7 : forall (q : Int), ((known_questions q) -> ((1 <= q) ∧ (q <= n)))) (PreH8 : (m = ((@Zlength Int) (missing)))) (PreH9 : (KnownFlagsBridge n known_questions known_flags)) ,
  ((( &( "only" ) )) # Int |->_)
  ** ((( &( "unknown" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.undef_full res (m + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) ,
forall (PreH1 : (Pre n missing known_questions)) (PreH2 : (2 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n)))) (PreH7 : forall (q : Int), ((known_questions q) -> ((1 <= q) ∧ (q <= n)))) (PreH8 : (m = ((@Zlength Int) (missing)))) (PreH9 : (KnownFlagsBridge n known_questions known_flags)) ,
  ((( &( "unknown" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.undef_full res (m + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) ,
forall (PreH1 : (Pre n missing known_questions)) (PreH2 : (2 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n)))) (PreH7 : forall (q : Int), ((known_questions q) -> ((1 <= q) ∧ (q <= n)))) (PreH8 : (m = ((@Zlength Int) (missing)))) (PreH9 : (KnownFlagsBridge n known_questions known_flags)) ,
  ((( &( "q" ) )) # Int |->_)
  ** ((( &( "only" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "unknown" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.undef_full res (m + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (q : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : ((Znth q known_flags (0 : Int)) = (0 : Int))) (PreH2 : (q <= n)) (PreH3 : (Pre n missing known_questions)) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n)))) (PreH9 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH10 : (m = ((@Zlength Int) (missing)))) (PreH11 : (1 <= q)) (PreH12 : (q <= (n + 1))) (PreH13 : ((0 : Int) <= unknown)) (PreH14 : (unknown <= (q - 1))) (PreH15 : ((0 : Int) <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions q unknown only)) (PreH18 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full known (n + 1) known_flags)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "unknown" ) )) # Int |-> (unknown))
  ** ((( &( "only" ) )) # Int |-> (only))
  ** (intArray.full a m missing)
  ** (charArray.undef_full res (m + 1))
|--
  “ ((unknown + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (unknown + 1)) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (q : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : ((Znth q known_flags (0 : Int)) = (0 : Int))) (PreH2 : (q <= n)) (PreH3 : (Pre n missing known_questions)) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n)))) (PreH9 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH10 : (m = ((@Zlength Int) (missing)))) (PreH11 : (1 <= q)) (PreH12 : (q <= (n + 1))) (PreH13 : ((0 : Int) <= unknown)) (PreH14 : (unknown <= (q - 1))) (PreH15 : ((0 : Int) <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions q unknown only)) (PreH18 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full known (n + 1) known_flags)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "unknown" ) )) # Int |-> (unknown))
  ** ((( &( "only" ) )) # Int |-> (only))
  ** (intArray.full a m missing)
  ** (charArray.undef_full res (m + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (q : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : ((Znth q known_flags (0 : Int)) = (0 : Int))) (PreH2 : (q <= n)) (PreH3 : (Pre n missing known_questions)) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n)))) (PreH9 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH10 : (m = ((@Zlength Int) (missing)))) (PreH11 : (1 <= q)) (PreH12 : (q <= (n + 1))) (PreH13 : ((0 : Int) <= unknown)) (PreH14 : (unknown <= (q - 1))) (PreH15 : ((0 : Int) <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions q unknown only)) (PreH18 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full known (n + 1) known_flags)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "unknown" ) )) # Int |-> ((unknown + 1)))
  ** ((( &( "only" ) )) # Int |-> (q))
  ** (intArray.full a m missing)
  ** (charArray.undef_full res (m + 1))
|--
  “ ((q + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (q + 1)) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (q : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : ((Znth q known_flags (0 : Int)) = (0 : Int))) (PreH2 : (q <= n)) (PreH3 : (Pre n missing known_questions)) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n)))) (PreH9 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH10 : (m = ((@Zlength Int) (missing)))) (PreH11 : (1 <= q)) (PreH12 : (q <= (n + 1))) (PreH13 : ((0 : Int) <= unknown)) (PreH14 : (unknown <= (q - 1))) (PreH15 : ((0 : Int) <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions q unknown only)) (PreH18 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full known (n + 1) known_flags)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "unknown" ) )) # Int |-> ((unknown + 1)))
  ** ((( &( "only" ) )) # Int |-> (q))
  ** (intArray.full a m missing)
  ** (charArray.undef_full res (m + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (q : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : ((Znth q known_flags (0 : Int)) ≠ (0 : Int))) (PreH2 : (q <= n)) (PreH3 : (Pre n missing known_questions)) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n)))) (PreH9 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH10 : (m = ((@Zlength Int) (missing)))) (PreH11 : (1 <= q)) (PreH12 : (q <= (n + 1))) (PreH13 : ((0 : Int) <= unknown)) (PreH14 : (unknown <= (q - 1))) (PreH15 : ((0 : Int) <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions q unknown only)) (PreH18 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full known (n + 1) known_flags)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "unknown" ) )) # Int |-> (unknown))
  ** ((( &( "only" ) )) # Int |-> (only))
  ** (intArray.full a m missing)
  ** (charArray.undef_full res (m + 1))
|--
  “ ((q + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (q + 1)) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (q : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : ((Znth q known_flags (0 : Int)) ≠ (0 : Int))) (PreH2 : (q <= n)) (PreH3 : (Pre n missing known_questions)) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n)))) (PreH9 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH10 : (m = ((@Zlength Int) (missing)))) (PreH11 : (1 <= q)) (PreH12 : (q <= (n + 1))) (PreH13 : ((0 : Int) <= unknown)) (PreH14 : (unknown <= (q - 1))) (PreH15 : ((0 : Int) <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions q unknown only)) (PreH18 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full known (n + 1) known_flags)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "unknown" ) )) # Int |-> (unknown))
  ** ((( &( "only" ) )) # Int |-> (only))
  ** (intArray.full a m missing)
  ** (charArray.undef_full res (m + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (q : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : (q > n)) (PreH2 : (Pre n missing known_questions)) (PreH3 : (2 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n)))) (PreH8 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH9 : (m = ((@Zlength Int) (missing)))) (PreH10 : (1 <= q)) (PreH11 : (q <= (n + 1))) (PreH12 : ((0 : Int) <= unknown)) (PreH13 : (unknown <= (q - 1))) (PreH14 : ((0 : Int) <= only)) (PreH15 : (only <= n)) (PreH16 : (UnknownPrefixSummary n known_questions q unknown only)) (PreH17 : (KnownFlagsBridge n known_questions known_flags)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** ((( &( "unknown" ) )) # Int |-> (unknown))
  ** ((( &( "only" ) )) # Int |-> (only))
  ** (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.undef_full res (m + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : ((Znth i missing (0 : Int)) = only)) (PreH2 : (unknown = 1)) (PreH3 : (unknown ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (Pre n missing known_questions)) (PreH6 : (2 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH11 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH12 : (m = ((@Zlength Int) (missing)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : ((0 : Int) <= unknown)) (PreH16 : (unknown <= n)) (PreH17 : ((0 : Int) <= only)) (PreH18 : (only <= n)) (PreH19 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH20 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH21 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full res (i + 1) (result_bytes ++ (49 :: (@List.nil Int))))
  ** (charArray.undef_seg res (i + 1) (m + 1))
  ** (intArray.full a m missing)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "unknown" ) )) # Int |-> (unknown))
  ** ((( &( "only" ) )) # Int |-> (only))
  ** (charArray.full known (n + 1) known_flags)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : ((Znth i missing (0 : Int)) = only)) (PreH2 : (unknown = 1)) (PreH3 : (unknown ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (Pre n missing known_questions)) (PreH6 : (2 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH11 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH12 : (m = ((@Zlength Int) (missing)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : ((0 : Int) <= unknown)) (PreH16 : (unknown <= n)) (PreH17 : ((0 : Int) <= only)) (PreH18 : (only <= n)) (PreH19 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH20 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH21 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full res (i + 1) (result_bytes ++ (49 :: (@List.nil Int))))
  ** (charArray.undef_seg res (i + 1) (m + 1))
  ** (intArray.full a m missing)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "unknown" ) )) # Int |-> (unknown))
  ** ((( &( "only" ) )) # Int |-> (only))
  ** (charArray.full known (n + 1) known_flags)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : (unknown = (0 : Int))) (PreH2 : (i < m)) (PreH3 : (Pre n missing known_questions)) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH9 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH10 : (m = ((@Zlength Int) (missing)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= unknown)) (PreH14 : (unknown <= n)) (PreH15 : ((0 : Int) <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH18 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH19 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full res (i + 1) (result_bytes ++ (49 :: (@List.nil Int))))
  ** (charArray.undef_seg res (i + 1) (m + 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "unknown" ) )) # Int |-> (unknown))
  ** ((( &( "only" ) )) # Int |-> (only))
  ** (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_14 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : (unknown = (0 : Int))) (PreH2 : (i < m)) (PreH3 : (Pre n missing known_questions)) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH9 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH10 : (m = ((@Zlength Int) (missing)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= unknown)) (PreH14 : (unknown <= n)) (PreH15 : ((0 : Int) <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH18 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH19 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full res (i + 1) (result_bytes ++ (49 :: (@List.nil Int))))
  ** (charArray.undef_seg res (i + 1) (m + 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "unknown" ) )) # Int |-> (unknown))
  ** ((( &( "only" ) )) # Int |-> (only))
  ** (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : (unknown ≠ 1)) (PreH2 : (unknown ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (Pre n missing known_questions)) (PreH5 : (2 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH10 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH11 : (m = ((@Zlength Int) (missing)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : ((0 : Int) <= unknown)) (PreH15 : (unknown <= n)) (PreH16 : ((0 : Int) <= only)) (PreH17 : (only <= n)) (PreH18 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH19 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH20 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full res (i + 1) (result_bytes ++ (48 :: (@List.nil Int))))
  ** (charArray.undef_seg res (i + 1) (m + 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "unknown" ) )) # Int |-> (unknown))
  ** ((( &( "only" ) )) # Int |-> (only))
  ** (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_16 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : (unknown ≠ 1)) (PreH2 : (unknown ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (Pre n missing known_questions)) (PreH5 : (2 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH10 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH11 : (m = ((@Zlength Int) (missing)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : ((0 : Int) <= unknown)) (PreH15 : (unknown <= n)) (PreH16 : ((0 : Int) <= only)) (PreH17 : (only <= n)) (PreH18 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH19 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH20 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full res (i + 1) (result_bytes ++ (48 :: (@List.nil Int))))
  ** (charArray.undef_seg res (i + 1) (m + 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "unknown" ) )) # Int |-> (unknown))
  ** ((( &( "only" ) )) # Int |-> (only))
  ** (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_17 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : ((Znth i missing (0 : Int)) ≠ only)) (PreH2 : (unknown = 1)) (PreH3 : (unknown ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (Pre n missing known_questions)) (PreH6 : (2 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH11 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH12 : (m = ((@Zlength Int) (missing)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : ((0 : Int) <= unknown)) (PreH16 : (unknown <= n)) (PreH17 : ((0 : Int) <= only)) (PreH18 : (only <= n)) (PreH19 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH20 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH21 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full res (i + 1) (result_bytes ++ (48 :: (@List.nil Int))))
  ** (charArray.undef_seg res (i + 1) (m + 1))
  ** (intArray.full a m missing)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "unknown" ) )) # Int |-> (unknown))
  ** ((( &( "only" ) )) # Int |-> (only))
  ** (charArray.full known (n + 1) known_flags)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_18 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : ((Znth i missing (0 : Int)) ≠ only)) (PreH2 : (unknown = 1)) (PreH3 : (unknown ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (Pre n missing known_questions)) (PreH6 : (2 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH11 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH12 : (m = ((@Zlength Int) (missing)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : ((0 : Int) <= unknown)) (PreH16 : (unknown <= n)) (PreH17 : ((0 : Int) <= only)) (PreH18 : (only <= n)) (PreH19 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH20 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH21 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full res (i + 1) (result_bytes ++ (48 :: (@List.nil Int))))
  ** (charArray.undef_seg res (i + 1) (m + 1))
  ** (intArray.full a m missing)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "unknown" ) )) # Int |-> (unknown))
  ** ((( &( "only" ) )) # Int |-> (only))
  ** (charArray.full known (n + 1) known_flags)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (Pre n missing known_questions)) (PreH3 : (2 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH8 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH9 : (m = ((@Zlength Int) (missing)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= unknown)) (PreH13 : (unknown <= n)) (PreH14 : ((0 : Int) <= only)) (PreH15 : (only <= n)) (PreH16 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH17 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH18 : (KnownFlagsBridge n known_questions known_flags)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "unknown" ) )) # Int |-> (unknown))
  ** ((( &( "only" ) )) # Int |-> (only))
  ** (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.full res i result_bytes)
  ** (charArray.undef_seg res i (m + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_20 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : (unknown ≠ (0 : Int))) (PreH2 : (i < m)) (PreH3 : (Pre n missing known_questions)) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH9 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH10 : (m = ((@Zlength Int) (missing)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= unknown)) (PreH14 : (unknown <= n)) (PreH15 : ((0 : Int) <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH18 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH19 : (KnownFlagsBridge n known_questions known_flags)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "unknown" ) )) # Int |-> (unknown))
  ** ((( &( "only" ) )) # Int |-> (only))
  ** (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.full res i result_bytes)
  ** (charArray.undef_seg res i (m + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_21 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : ((Znth i missing (0 : Int)) = only)) (PreH2 : (unknown = 1)) (PreH3 : (unknown ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (Pre n missing known_questions)) (PreH6 : (2 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH11 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH12 : (m = ((@Zlength Int) (missing)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : ((0 : Int) <= unknown)) (PreH16 : (unknown <= n)) (PreH17 : ((0 : Int) <= only)) (PreH18 : (only <= n)) (PreH19 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH20 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH21 : (KnownFlagsBridge n known_questions known_flags)) ,
  (intArray.full a m missing)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "unknown" ) )) # Int |-> (unknown))
  ** ((( &( "only" ) )) # Int |-> (only))
  ** (charArray.full known (n + 1) known_flags)
  ** (charArray.full res i result_bytes)
  ** (charArray.undef_seg res i (m + 1))
|--
  “ (49 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 49) ”

noncomputable def solver_safety_wit_22 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : (unknown = (0 : Int))) (PreH2 : (i < m)) (PreH3 : (Pre n missing known_questions)) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH9 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH10 : (m = ((@Zlength Int) (missing)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= unknown)) (PreH14 : (unknown <= n)) (PreH15 : ((0 : Int) <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH18 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH19 : (KnownFlagsBridge n known_questions known_flags)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "unknown" ) )) # Int |-> (unknown))
  ** ((( &( "only" ) )) # Int |-> (only))
  ** (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.full res i result_bytes)
  ** (charArray.undef_seg res i (m + 1))
|--
  “ (49 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 49) ”

noncomputable def solver_safety_wit_23 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : (unknown ≠ 1)) (PreH2 : (unknown ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (Pre n missing known_questions)) (PreH5 : (2 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH10 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH11 : (m = ((@Zlength Int) (missing)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : ((0 : Int) <= unknown)) (PreH15 : (unknown <= n)) (PreH16 : ((0 : Int) <= only)) (PreH17 : (only <= n)) (PreH18 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH19 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH20 : (KnownFlagsBridge n known_questions known_flags)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "unknown" ) )) # Int |-> (unknown))
  ** ((( &( "only" ) )) # Int |-> (only))
  ** (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.full res i result_bytes)
  ** (charArray.undef_seg res i (m + 1))
|--
  “ (48 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 48) ”

noncomputable def solver_safety_wit_24 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : ((Znth i missing (0 : Int)) ≠ only)) (PreH2 : (unknown = 1)) (PreH3 : (unknown ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (Pre n missing known_questions)) (PreH6 : (2 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH11 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH12 : (m = ((@Zlength Int) (missing)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : ((0 : Int) <= unknown)) (PreH16 : (unknown <= n)) (PreH17 : ((0 : Int) <= only)) (PreH18 : (only <= n)) (PreH19 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH20 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH21 : (KnownFlagsBridge n known_questions known_flags)) ,
  (intArray.full a m missing)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "unknown" ) )) # Int |-> (unknown))
  ** ((( &( "only" ) )) # Int |-> (only))
  ** (charArray.full known (n + 1) known_flags)
  ** (charArray.full res i result_bytes)
  ** (charArray.undef_seg res i (m + 1))
|--
  “ (48 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 48) ”

noncomputable def solver_safety_wit_25 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (Pre n missing known_questions)) (PreH3 : (2 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH8 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH9 : (m = ((@Zlength Int) (missing)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= unknown)) (PreH13 : (unknown <= n)) (PreH14 : ((0 : Int) <= only)) (PreH15 : (only <= n)) (PreH16 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH17 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH18 : (KnownFlagsBridge n known_questions known_flags)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "known" ) )) # Ptr |-> (known))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "res" ) )) # Ptr |-> (res))
  ** ((( &( "unknown" ) )) # Int |-> (unknown))
  ** ((( &( "only" ) )) # Int |-> (only))
  ** (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.full res i result_bytes)
  ** (charArray.undef_seg res i (m + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) ,
forall (PreH1 : (Pre n missing known_questions)) (PreH2 : (2 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n)))) (PreH7 : forall (q : Int), ((known_questions q) -> ((1 <= q) ∧ (q <= n)))) (PreH8 : (m = ((@Zlength Int) (missing)))) (PreH9 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.undef_full res (m + 1))
|--
  “ (Pre n missing known_questions) ” &&
  “ (2 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n))) ” &&
  “ forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n))) ” &&
  “ (m = ((@Zlength Int) (missing))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (1 - 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (UnknownPrefixSummary n known_questions 1 (0 : Int) (0 : Int)) ” &&
  “ (KnownFlagsBridge n known_questions known_flags) ”
  &&  (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.undef_full res (m + 1))
) ∨
(
forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (m : Int) ,
forall (PreH1 : (Pre n missing known_questions)) (PreH2 : (2 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n)))) (PreH7 : forall (q : Int), ((known_questions q) -> ((1 <= q) ∧ (q <= n)))) (PreH8 : (m = ((@Zlength Int) (missing)))) (PreH9 : (KnownFlagsBridge n known_questions known_flags)) ,
  TT && emp 
|--
  “ (UnknownPrefixSummary n known_questions 1 (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (m : Int) ,
forall (PreH1 : (Pre n missing known_questions)) (PreH2 : (2 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n)))) (PreH7 : forall (q : Int), ((known_questions q) -> ((1 <= q) ∧ (q <= n)))) (PreH8 : (m = ((@Zlength Int) (missing)))) (PreH9 : (KnownFlagsBridge n known_questions known_flags)) ,
  (UnknownPrefixSummary n known_questions 1 (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_2_1 : Prop :=
  (
forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (q : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : ((Znth q known_flags (0 : Int)) = (0 : Int))) (PreH2 : (q <= n)) (PreH3 : (Pre n missing known_questions)) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n)))) (PreH9 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH10 : (m = ((@Zlength Int) (missing)))) (PreH11 : (1 <= q)) (PreH12 : (q <= (n + 1))) (PreH13 : ((0 : Int) <= unknown)) (PreH14 : (unknown <= (q - 1))) (PreH15 : ((0 : Int) <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions q unknown only)) (PreH18 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.undef_full res (m + 1))
|--
  “ (Pre n missing known_questions) ” &&
  “ (2 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n))) ” &&
  “ forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n))) ” &&
  “ (m = ((@Zlength Int) (missing))) ” &&
  “ (1 <= (q + 1)) ” &&
  “ ((q + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= (unknown + 1)) ” &&
  “ ((unknown + 1) <= ((q + 1) - 1)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= n) ” &&
  “ (UnknownPrefixSummary n known_questions (q + 1) (unknown + 1) q) ” &&
  “ (KnownFlagsBridge n known_questions known_flags) ”
  &&  (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.undef_full res (m + 1))
) ∨
(
forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (m : Int) (q : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : ((Znth q known_flags (0 : Int)) = (0 : Int))) (PreH2 : (q <= n)) (PreH3 : (Pre n missing known_questions)) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n)))) (PreH9 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH10 : (m = ((@Zlength Int) (missing)))) (PreH11 : (1 <= q)) (PreH12 : (q <= (n + 1))) (PreH13 : ((0 : Int) <= unknown)) (PreH14 : (unknown <= (q - 1))) (PreH15 : ((0 : Int) <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions q unknown only)) (PreH18 : (KnownFlagsBridge n known_questions known_flags)) ,
  TT && emp 
|--
  “ (UnknownPrefixSummary n known_questions (q + 1) (unknown + 1) q) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (m : Int) (q : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : ((Znth q known_flags (0 : Int)) = (0 : Int))) (PreH2 : (q <= n)) (PreH3 : (Pre n missing known_questions)) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n)))) (PreH9 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH10 : (m = ((@Zlength Int) (missing)))) (PreH11 : (1 <= q)) (PreH12 : (q <= (n + 1))) (PreH13 : ((0 : Int) <= unknown)) (PreH14 : (unknown <= (q - 1))) (PreH15 : ((0 : Int) <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions q unknown only)) (PreH18 : (KnownFlagsBridge n known_questions known_flags)) ,
  (UnknownPrefixSummary n known_questions (q + 1) (unknown + 1) q)

noncomputable def solver_entail_wit_2_2 : Prop :=
  (
forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (q : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : ((Znth q known_flags (0 : Int)) ≠ (0 : Int))) (PreH2 : (q <= n)) (PreH3 : (Pre n missing known_questions)) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n)))) (PreH9 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH10 : (m = ((@Zlength Int) (missing)))) (PreH11 : (1 <= q)) (PreH12 : (q <= (n + 1))) (PreH13 : ((0 : Int) <= unknown)) (PreH14 : (unknown <= (q - 1))) (PreH15 : ((0 : Int) <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions q unknown only)) (PreH18 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.undef_full res (m + 1))
|--
  “ (Pre n missing known_questions) ” &&
  “ (2 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n))) ” &&
  “ forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n))) ” &&
  “ (m = ((@Zlength Int) (missing))) ” &&
  “ (1 <= (q + 1)) ” &&
  “ ((q + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= unknown) ” &&
  “ (unknown <= ((q + 1) - 1)) ” &&
  “ ((0 : Int) <= only) ” &&
  “ (only <= n) ” &&
  “ (UnknownPrefixSummary n known_questions (q + 1) unknown only) ” &&
  “ (KnownFlagsBridge n known_questions known_flags) ”
  &&  (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.undef_full res (m + 1))
) ∨
(
forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (m : Int) (q : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : ((Znth q known_flags (0 : Int)) ≠ (0 : Int))) (PreH2 : (q <= n)) (PreH3 : (Pre n missing known_questions)) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n)))) (PreH9 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH10 : (m = ((@Zlength Int) (missing)))) (PreH11 : (1 <= q)) (PreH12 : (q <= (n + 1))) (PreH13 : ((0 : Int) <= unknown)) (PreH14 : (unknown <= (q - 1))) (PreH15 : ((0 : Int) <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions q unknown only)) (PreH18 : (KnownFlagsBridge n known_questions known_flags)) ,
  TT && emp 
|--
  “ (UnknownPrefixSummary n known_questions (q + 1) unknown only) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (m : Int) (q : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : ((Znth q known_flags (0 : Int)) ≠ (0 : Int))) (PreH2 : (q <= n)) (PreH3 : (Pre n missing known_questions)) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n)))) (PreH9 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH10 : (m = ((@Zlength Int) (missing)))) (PreH11 : (1 <= q)) (PreH12 : (q <= (n + 1))) (PreH13 : ((0 : Int) <= unknown)) (PreH14 : (unknown <= (q - 1))) (PreH15 : ((0 : Int) <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions q unknown only)) (PreH18 : (KnownFlagsBridge n known_questions known_flags)) ,
  (UnknownPrefixSummary n known_questions (q + 1) unknown only)

noncomputable def solver_entail_wit_3 : Prop :=
  (
forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (q : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : (q > n)) (PreH2 : (Pre n missing known_questions)) (PreH3 : (2 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n)))) (PreH8 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH9 : (m = ((@Zlength Int) (missing)))) (PreH10 : (1 <= q)) (PreH11 : (q <= (n + 1))) (PreH12 : ((0 : Int) <= unknown)) (PreH13 : (unknown <= (q - 1))) (PreH14 : ((0 : Int) <= only)) (PreH15 : (only <= n)) (PreH16 : (UnknownPrefixSummary n known_questions q unknown only)) (PreH17 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.undef_full res (m + 1))
|--
  EX out : (List Int), EX result_bytes : (List Int),
  “ (Pre n missing known_questions) ” &&
  “ (2 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n))) ” &&
  “ forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n))) ” &&
  “ (m = ((@Zlength Int) (missing))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((0 : Int) <= unknown) ” &&
  “ (unknown <= n) ” &&
  “ ((0 : Int) <= only) ” &&
  “ (only <= n) ” &&
  “ (UnknownPrefixSummary n known_questions (n + 1) unknown only) ” &&
  “ (ResultPrefix n missing known_questions (0 : Int) out result_bytes) ” &&
  “ (KnownFlagsBridge n known_questions known_flags) ”
  &&  (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.full res (0 : Int) result_bytes)
  ** (charArray.undef_seg res (0 : Int) (m + 1))
) ∨
(
forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (m : Int) (q : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : (q > n)) (PreH2 : (Pre n missing known_questions)) (PreH3 : (2 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n)))) (PreH8 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH9 : (m = ((@Zlength Int) (missing)))) (PreH10 : (1 <= q)) (PreH11 : (q <= (n + 1))) (PreH12 : ((0 : Int) <= unknown)) (PreH13 : (unknown <= (q - 1))) (PreH14 : ((0 : Int) <= only)) (PreH15 : (only <= n)) (PreH16 : (UnknownPrefixSummary n known_questions q unknown only)) (PreH17 : (KnownFlagsBridge n known_questions known_flags)) ,
  TT && emp 
|--
  EX out : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (missing))) ” &&
  “ (unknown <= n) ” &&
  “ (UnknownPrefixSummary n known_questions (n + 1) unknown only) ” &&
  “ (ResultPrefix n missing known_questions (0 : Int) out (@List.nil Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_1 : Prop :=
  (
forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : ((Znth i missing (0 : Int)) = only)) (PreH2 : (unknown = 1)) (PreH3 : (unknown ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (Pre n missing known_questions)) (PreH6 : (2 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH11 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH12 : (m = ((@Zlength Int) (missing)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : ((0 : Int) <= unknown)) (PreH16 : (unknown <= n)) (PreH17 : ((0 : Int) <= only)) (PreH18 : (only <= n)) (PreH19 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH20 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH21 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full res (i + 1) (result_bytes ++ (49 :: (@List.nil Int))))
  ** (charArray.undef_seg res (i + 1) (m + 1))
  ** (intArray.full a m missing)
  ** (charArray.full known (n + 1) known_flags)
|--
  EX out_2 : (List Int), EX result_bytes_2 : (List Int),
  “ (Pre n missing known_questions) ” &&
  “ (2 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n))) ” &&
  “ forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n))) ” &&
  “ (m = ((@Zlength Int) (missing))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) <= unknown) ” &&
  “ (unknown <= n) ” &&
  “ ((0 : Int) <= only) ” &&
  “ (only <= n) ” &&
  “ (UnknownPrefixSummary n known_questions (n + 1) unknown only) ” &&
  “ (ResultPrefix n missing known_questions (i + 1) out_2 result_bytes_2) ” &&
  “ (KnownFlagsBridge n known_questions known_flags) ”
  &&  (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.full res (i + 1) result_bytes_2)
  ** (charArray.undef_seg res (i + 1) (m + 1))
) ∨
(
forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (m : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : ((Znth i missing (0 : Int)) = only)) (PreH2 : (unknown = 1)) (PreH3 : (unknown ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (Pre n missing known_questions)) (PreH6 : (2 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH11 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH12 : (m = ((@Zlength Int) (missing)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : ((0 : Int) <= unknown)) (PreH16 : (unknown <= n)) (PreH17 : ((0 : Int) <= only)) (PreH18 : (only <= n)) (PreH19 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH20 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH21 : (KnownFlagsBridge n known_questions known_flags)) ,
  TT && emp 
|--
  EX out_2 : (List Int),
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (missing))) ” &&
  “ (ResultPrefix n missing known_questions (i + 1) out_2 (result_bytes ++ (49 :: (@List.nil Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_2 : Prop :=
  (
forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : (unknown = (0 : Int))) (PreH2 : (i < m)) (PreH3 : (Pre n missing known_questions)) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH9 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH10 : (m = ((@Zlength Int) (missing)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= unknown)) (PreH14 : (unknown <= n)) (PreH15 : ((0 : Int) <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH18 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH19 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full res (i + 1) (result_bytes ++ (49 :: (@List.nil Int))))
  ** (charArray.undef_seg res (i + 1) (m + 1))
  ** (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
|--
  EX out_2 : (List Int), EX result_bytes_2 : (List Int),
  “ (Pre n missing known_questions) ” &&
  “ (2 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n))) ” &&
  “ forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n))) ” &&
  “ (m = ((@Zlength Int) (missing))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) <= unknown) ” &&
  “ (unknown <= n) ” &&
  “ ((0 : Int) <= only) ” &&
  “ (only <= n) ” &&
  “ (UnknownPrefixSummary n known_questions (n + 1) unknown only) ” &&
  “ (ResultPrefix n missing known_questions (i + 1) out_2 result_bytes_2) ” &&
  “ (KnownFlagsBridge n known_questions known_flags) ”
  &&  (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.full res (i + 1) result_bytes_2)
  ** (charArray.undef_seg res (i + 1) (m + 1))
) ∨
(
forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (m : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : (unknown = (0 : Int))) (PreH2 : (i < m)) (PreH3 : (Pre n missing known_questions)) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH9 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH10 : (m = ((@Zlength Int) (missing)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= unknown)) (PreH14 : (unknown <= n)) (PreH15 : ((0 : Int) <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH18 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH19 : (KnownFlagsBridge n known_questions known_flags)) ,
  TT && emp 
|--
  EX out_2 : (List Int),
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (missing))) ” &&
  “ (ResultPrefix n missing known_questions (i + 1) out_2 (result_bytes ++ (49 :: (@List.nil Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_3 : Prop :=
  (
forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : (unknown ≠ 1)) (PreH2 : (unknown ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (Pre n missing known_questions)) (PreH5 : (2 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH10 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH11 : (m = ((@Zlength Int) (missing)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : ((0 : Int) <= unknown)) (PreH15 : (unknown <= n)) (PreH16 : ((0 : Int) <= only)) (PreH17 : (only <= n)) (PreH18 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH19 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH20 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full res (i + 1) (result_bytes ++ (48 :: (@List.nil Int))))
  ** (charArray.undef_seg res (i + 1) (m + 1))
  ** (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
|--
  EX out_2 : (List Int), EX result_bytes_2 : (List Int),
  “ (Pre n missing known_questions) ” &&
  “ (2 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n))) ” &&
  “ forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n))) ” &&
  “ (m = ((@Zlength Int) (missing))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) <= unknown) ” &&
  “ (unknown <= n) ” &&
  “ ((0 : Int) <= only) ” &&
  “ (only <= n) ” &&
  “ (UnknownPrefixSummary n known_questions (n + 1) unknown only) ” &&
  “ (ResultPrefix n missing known_questions (i + 1) out_2 result_bytes_2) ” &&
  “ (KnownFlagsBridge n known_questions known_flags) ”
  &&  (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.full res (i + 1) result_bytes_2)
  ** (charArray.undef_seg res (i + 1) (m + 1))
) ∨
(
forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (m : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : (unknown ≠ 1)) (PreH2 : (unknown ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (Pre n missing known_questions)) (PreH5 : (2 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH10 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH11 : (m = ((@Zlength Int) (missing)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : ((0 : Int) <= unknown)) (PreH15 : (unknown <= n)) (PreH16 : ((0 : Int) <= only)) (PreH17 : (only <= n)) (PreH18 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH19 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH20 : (KnownFlagsBridge n known_questions known_flags)) ,
  TT && emp 
|--
  EX out_2 : (List Int),
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (missing))) ” &&
  “ (ResultPrefix n missing known_questions (i + 1) out_2 (result_bytes ++ (48 :: (@List.nil Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_4 : Prop :=
  (
forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : ((Znth i missing (0 : Int)) ≠ only)) (PreH2 : (unknown = 1)) (PreH3 : (unknown ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (Pre n missing known_questions)) (PreH6 : (2 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH11 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH12 : (m = ((@Zlength Int) (missing)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : ((0 : Int) <= unknown)) (PreH16 : (unknown <= n)) (PreH17 : ((0 : Int) <= only)) (PreH18 : (only <= n)) (PreH19 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH20 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH21 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full res (i + 1) (result_bytes ++ (48 :: (@List.nil Int))))
  ** (charArray.undef_seg res (i + 1) (m + 1))
  ** (intArray.full a m missing)
  ** (charArray.full known (n + 1) known_flags)
|--
  EX out_2 : (List Int), EX result_bytes_2 : (List Int),
  “ (Pre n missing known_questions) ” &&
  “ (2 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n))) ” &&
  “ forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n))) ” &&
  “ (m = ((@Zlength Int) (missing))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ ((0 : Int) <= unknown) ” &&
  “ (unknown <= n) ” &&
  “ ((0 : Int) <= only) ” &&
  “ (only <= n) ” &&
  “ (UnknownPrefixSummary n known_questions (n + 1) unknown only) ” &&
  “ (ResultPrefix n missing known_questions (i + 1) out_2 result_bytes_2) ” &&
  “ (KnownFlagsBridge n known_questions known_flags) ”
  &&  (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.full res (i + 1) result_bytes_2)
  ** (charArray.undef_seg res (i + 1) (m + 1))
) ∨
(
forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (m : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : ((Znth i missing (0 : Int)) ≠ only)) (PreH2 : (unknown = 1)) (PreH3 : (unknown ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (Pre n missing known_questions)) (PreH6 : (2 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH11 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH12 : (m = ((@Zlength Int) (missing)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : ((0 : Int) <= unknown)) (PreH16 : (unknown <= n)) (PreH17 : ((0 : Int) <= only)) (PreH18 : (only <= n)) (PreH19 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH20 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH21 : (KnownFlagsBridge n known_questions known_flags)) ,
  TT && emp 
|--
  EX out_2 : (List Int),
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (missing))) ” &&
  “ (ResultPrefix n missing known_questions (i + 1) out_2 (result_bytes ++ (48 :: (@List.nil Int)))) ”
  &&  emp
)

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (Pre n missing known_questions)) (PreH3 : (2 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH8 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH9 : (m = ((@Zlength Int) (missing)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= unknown)) (PreH13 : (unknown <= n)) (PreH14 : ((0 : Int) <= only)) (PreH15 : (only <= n)) (PreH16 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH17 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH18 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full res (i + 1) (result_bytes ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg res (i + 1) (m + 1))
  ** (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
|--
  EX out_2 : (List Int), EX result_bytes_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P015_2051C_preparing_for_the_exam_lib.Spec  n missing known_questions out_2) ” &&
  “ (ResultStringBridge out_2 result_bytes_2) ”
  &&  (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.full res (m + 1) result_bytes_2)
) ∨
(
forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (Pre n missing known_questions)) (PreH3 : (2 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH8 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH9 : (m = ((@Zlength Int) (missing)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= unknown)) (PreH13 : (unknown <= n)) (PreH14 : ((0 : Int) <= only)) (PreH15 : (only <= n)) (PreH16 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH17 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH18 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full res (i + 1) (result_bytes ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX out_2 : (List Int), EX result_bytes_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P015_2051C_preparing_for_the_exam_lib.Spec  n missing known_questions out_2) ” &&
  “ (ResultStringBridge out_2 result_bytes_2) ”
  &&  (charArray.full res (m + 1) result_bytes_2)
)

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (q : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : (q <= n)) (PreH2 : (Pre n missing known_questions)) (PreH3 : (2 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n)))) (PreH8 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH9 : (m = ((@Zlength Int) (missing)))) (PreH10 : (1 <= q)) (PreH11 : (q <= (n + 1))) (PreH12 : ((0 : Int) <= unknown)) (PreH13 : (unknown <= (q - 1))) (PreH14 : ((0 : Int) <= only)) (PreH15 : (only <= n)) (PreH16 : (UnknownPrefixSummary n known_questions q unknown only)) (PreH17 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.undef_full res (m + 1))
|--
  “ (q <= n) ” &&
  “ (Pre n missing known_questions) ” &&
  “ (2 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> ((1 <= (Znth i missing (0 : Int))) ∧ ((Znth i missing (0 : Int)) <= n))) ” &&
  “ forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n))) ” &&
  “ (m = ((@Zlength Int) (missing))) ” &&
  “ (1 <= q) ” &&
  “ (q <= (n + 1)) ” &&
  “ ((0 : Int) <= unknown) ” &&
  “ (unknown <= (q - 1)) ” &&
  “ ((0 : Int) <= only) ” &&
  “ (only <= n) ” &&
  “ (UnknownPrefixSummary n known_questions q unknown only) ” &&
  “ (KnownFlagsBridge n known_questions known_flags) ”
  &&  (((known + (q * sizeof(CHAR)))) # Char |-> ((Znth q known_flags (0 : Int))))
  ** (charArray.missing_i known q (0 : Int) (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.undef_full res (m + 1))

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : (unknown = 1)) (PreH2 : (unknown ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (Pre n missing known_questions)) (PreH5 : (2 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH10 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH11 : (m = ((@Zlength Int) (missing)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : ((0 : Int) <= unknown)) (PreH15 : (unknown <= n)) (PreH16 : ((0 : Int) <= only)) (PreH17 : (only <= n)) (PreH18 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH19 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH20 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.full res i result_bytes)
  ** (charArray.undef_seg res i (m + 1))
|--
  “ (unknown = 1) ” &&
  “ (unknown ≠ (0 : Int)) ” &&
  “ (i < m) ” &&
  “ (Pre n missing known_questions) ” &&
  “ (2 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n))) ” &&
  “ forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n))) ” &&
  “ (m = ((@Zlength Int) (missing))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= unknown) ” &&
  “ (unknown <= n) ” &&
  “ ((0 : Int) <= only) ” &&
  “ (only <= n) ” &&
  “ (UnknownPrefixSummary n known_questions (n + 1) unknown only) ” &&
  “ (ResultPrefix n missing known_questions i out result_bytes) ” &&
  “ (KnownFlagsBridge n known_questions known_flags) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i missing (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) m missing)
  ** (charArray.full known (n + 1) known_flags)
  ** (charArray.full res i result_bytes)
  ** (charArray.undef_seg res i (m + 1))

noncomputable def solver_partial_solve_wit_3 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : ((Znth i missing (0 : Int)) = only)) (PreH2 : (unknown = 1)) (PreH3 : (unknown ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (Pre n missing known_questions)) (PreH6 : (2 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH11 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH12 : (m = ((@Zlength Int) (missing)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : ((0 : Int) <= unknown)) (PreH16 : (unknown <= n)) (PreH17 : ((0 : Int) <= only)) (PreH18 : (only <= n)) (PreH19 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH20 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH21 : (KnownFlagsBridge n known_questions known_flags)) ,
  (intArray.full a m missing)
  ** (charArray.full known (n + 1) known_flags)
  ** (charArray.full res i result_bytes)
  ** (charArray.undef_seg res i (m + 1))
|--
  “ ((Znth i missing (0 : Int)) = only) ” &&
  “ (unknown = 1) ” &&
  “ (unknown ≠ (0 : Int)) ” &&
  “ (i < m) ” &&
  “ (Pre n missing known_questions) ” &&
  “ (2 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n))) ” &&
  “ forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n))) ” &&
  “ (m = ((@Zlength Int) (missing))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= unknown) ” &&
  “ (unknown <= n) ” &&
  “ ((0 : Int) <= only) ” &&
  “ (only <= n) ” &&
  “ (UnknownPrefixSummary n known_questions (n + 1) unknown only) ” &&
  “ (ResultPrefix n missing known_questions i out result_bytes) ” &&
  “ (KnownFlagsBridge n known_questions known_flags) ”
  &&  (((res + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg res (i + 1) (m + 1))
  ** (intArray.full a m missing)
  ** (charArray.full known (n + 1) known_flags)
  ** (charArray.full res i result_bytes)

noncomputable def solver_partial_solve_wit_4 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : (unknown = (0 : Int))) (PreH2 : (i < m)) (PreH3 : (Pre n missing known_questions)) (PreH4 : (2 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH9 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH10 : (m = ((@Zlength Int) (missing)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= m)) (PreH13 : ((0 : Int) <= unknown)) (PreH14 : (unknown <= n)) (PreH15 : ((0 : Int) <= only)) (PreH16 : (only <= n)) (PreH17 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH18 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH19 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.full res i result_bytes)
  ** (charArray.undef_seg res i (m + 1))
|--
  “ (unknown = (0 : Int)) ” &&
  “ (i < m) ” &&
  “ (Pre n missing known_questions) ” &&
  “ (2 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n))) ” &&
  “ forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n))) ” &&
  “ (m = ((@Zlength Int) (missing))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= unknown) ” &&
  “ (unknown <= n) ” &&
  “ ((0 : Int) <= only) ” &&
  “ (only <= n) ” &&
  “ (UnknownPrefixSummary n known_questions (n + 1) unknown only) ” &&
  “ (ResultPrefix n missing known_questions i out result_bytes) ” &&
  “ (KnownFlagsBridge n known_questions known_flags) ”
  &&  (((res + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg res (i + 1) (m + 1))
  ** (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.full res i result_bytes)

noncomputable def solver_partial_solve_wit_5 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : (unknown ≠ 1)) (PreH2 : (unknown ≠ (0 : Int))) (PreH3 : (i < m)) (PreH4 : (Pre n missing known_questions)) (PreH5 : (2 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH10 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH11 : (m = ((@Zlength Int) (missing)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : ((0 : Int) <= unknown)) (PreH15 : (unknown <= n)) (PreH16 : ((0 : Int) <= only)) (PreH17 : (only <= n)) (PreH18 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH19 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH20 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.full res i result_bytes)
  ** (charArray.undef_seg res i (m + 1))
|--
  “ (unknown ≠ 1) ” &&
  “ (unknown ≠ (0 : Int)) ” &&
  “ (i < m) ” &&
  “ (Pre n missing known_questions) ” &&
  “ (2 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n))) ” &&
  “ forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n))) ” &&
  “ (m = ((@Zlength Int) (missing))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= unknown) ” &&
  “ (unknown <= n) ” &&
  “ ((0 : Int) <= only) ” &&
  “ (only <= n) ” &&
  “ (UnknownPrefixSummary n known_questions (n + 1) unknown only) ” &&
  “ (ResultPrefix n missing known_questions i out result_bytes) ” &&
  “ (KnownFlagsBridge n known_questions known_flags) ”
  &&  (((res + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg res (i + 1) (m + 1))
  ** (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.full res i result_bytes)

noncomputable def solver_partial_solve_wit_6 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : ((Znth i missing (0 : Int)) ≠ only)) (PreH2 : (unknown = 1)) (PreH3 : (unknown ≠ (0 : Int))) (PreH4 : (i < m)) (PreH5 : (Pre n missing known_questions)) (PreH6 : (2 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH11 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH12 : (m = ((@Zlength Int) (missing)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= m)) (PreH15 : ((0 : Int) <= unknown)) (PreH16 : (unknown <= n)) (PreH17 : ((0 : Int) <= only)) (PreH18 : (only <= n)) (PreH19 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH20 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH21 : (KnownFlagsBridge n known_questions known_flags)) ,
  (intArray.full a m missing)
  ** (charArray.full known (n + 1) known_flags)
  ** (charArray.full res i result_bytes)
  ** (charArray.undef_seg res i (m + 1))
|--
  “ ((Znth i missing (0 : Int)) ≠ only) ” &&
  “ (unknown = 1) ” &&
  “ (unknown ≠ (0 : Int)) ” &&
  “ (i < m) ” &&
  “ (Pre n missing known_questions) ” &&
  “ (2 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n))) ” &&
  “ forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n))) ” &&
  “ (m = ((@Zlength Int) (missing))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= unknown) ” &&
  “ (unknown <= n) ” &&
  “ ((0 : Int) <= only) ” &&
  “ (only <= n) ” &&
  “ (UnknownPrefixSummary n known_questions (n + 1) unknown only) ” &&
  “ (ResultPrefix n missing known_questions i out result_bytes) ” &&
  “ (KnownFlagsBridge n known_questions known_flags) ”
  &&  (((res + (i * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg res (i + 1) (m + 1))
  ** (intArray.full a m missing)
  ** (charArray.full known (n + 1) known_flags)
  ** (charArray.full res i result_bytes)

noncomputable def solver_partial_solve_wit_7 : Prop :=
  forall (missing : (List Int)) (known_questions : (Int -> Prop)) (known_flags : (List Int)) (n : Int) (known : Int) (a : Int) (m : Int) (res : Int) (out : (List Int)) (result_bytes : (List Int)) (i : Int) (unknown : Int) (only : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (Pre n missing known_questions)) (PreH3 : (2 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n)))) (PreH8 : forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n)))) (PreH9 : (m = ((@Zlength Int) (missing)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= m)) (PreH12 : ((0 : Int) <= unknown)) (PreH13 : (unknown <= n)) (PreH14 : ((0 : Int) <= only)) (PreH15 : (only <= n)) (PreH16 : (UnknownPrefixSummary n known_questions (n + 1) unknown only)) (PreH17 : (ResultPrefix n missing known_questions i out result_bytes)) (PreH18 : (KnownFlagsBridge n known_questions known_flags)) ,
  (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.full res i result_bytes)
  ** (charArray.undef_seg res i (m + 1))
|--
  “ (i >= m) ” &&
  “ (Pre n missing known_questions) ” &&
  “ (2 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < m)) -> ((1 <= (Znth j missing (0 : Int))) ∧ ((Znth j missing (0 : Int)) <= n))) ” &&
  “ forall (x : Int), ((known_questions x) -> ((1 <= x) ∧ (x <= n))) ” &&
  “ (m = ((@Zlength Int) (missing))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= m) ” &&
  “ ((0 : Int) <= unknown) ” &&
  “ (unknown <= n) ” &&
  “ ((0 : Int) <= only) ” &&
  “ (only <= n) ” &&
  “ (UnknownPrefixSummary n known_questions (n + 1) unknown only) ” &&
  “ (ResultPrefix n missing known_questions i out result_bytes) ” &&
  “ (KnownFlagsBridge n known_questions known_flags) ”
  &&  (((res + (m * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_missing_i res m i (m + 1))
  ** (charArray.full known (n + 1) known_flags)
  ** (intArray.full a m missing)
  ** (charArray.full res i result_bytes)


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
  proof_of_solver_safety_wit_17 : solver_safety_wit_17
  proof_of_solver_safety_wit_18 : solver_safety_wit_18
  proof_of_solver_safety_wit_19 : solver_safety_wit_19
  proof_of_solver_safety_wit_20 : solver_safety_wit_20
  proof_of_solver_safety_wit_21 : solver_safety_wit_21
  proof_of_solver_safety_wit_22 : solver_safety_wit_22
  proof_of_solver_safety_wit_23 : solver_safety_wit_23
  proof_of_solver_safety_wit_24 : solver_safety_wit_24
  proof_of_solver_safety_wit_25 : solver_safety_wit_25
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2
  proof_of_solver_entail_wit_3 : solver_entail_wit_3
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2
  proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3
  proof_of_solver_entail_wit_4_4 : solver_entail_wit_4_4
  proof_of_solver_return_wit_1 : solver_return_wit_1

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P015_2051C_preparing_for_the_exam_goal
