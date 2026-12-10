import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P038_1903C_theofanis_nightmare_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P038_1903C_theofanis_nightmare_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P038_1903C_theofanis_nightmare_lib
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
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (1 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= 100000000)))) ,
  ((( &( "answer" ) )) # Int64 |->_)
  ** ((( &( "suffix" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full a n input)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (1 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= 100000000)))) ,
  ((( &( "suffix" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full a n input)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (1 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= 100000000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "answer" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "suffix" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full a n input)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (1 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= 100000000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "answer" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "suffix" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full a n input)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (1 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100000)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH5 : ((-1) <= i)) (PreH6 : (i < n)) (PreH7 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH8 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH9 : ((-10000000000000) <= answer)) (PreH10 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH11 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH12 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH13 : (SuffixContributionSum input (i + 1) answer)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "suffix" ) )) # Int64 |-> (suffix))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (int64Array.full a n input)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (1 <= ((@Zlength Int) (input)))) (PreH4 : (((@Zlength Int) (input)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH9 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH10 : ((-10000000000000) <= answer)) (PreH11 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH12 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH13 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH14 : (SuffixContributionSum input (i + 1) answer)) ,
  (int64Array.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "suffix" ) )) # Int64 |-> (suffix))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
|--
  “ ((suffix + (Znth i input (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (suffix + (Znth i input (0 : Int)))) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (1 <= ((@Zlength Int) (input)))) (PreH4 : (((@Zlength Int) (input)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH9 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH10 : ((-10000000000000) <= answer)) (PreH11 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH12 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH13 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH14 : (SuffixContributionSum input (i + 1) answer)) ,
  (int64Array.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "suffix" ) )) # Int64 |-> ((suffix + (Znth i input (0 : Int)))))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : (i ≠ (0 : Int))) (PreH2 : (i >= (0 : Int))) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= ((@Zlength Int) (input)))) (PreH5 : (((@Zlength Int) (input)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH7 : ((-1) <= i)) (PreH8 : (i < n)) (PreH9 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH10 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH11 : ((-10000000000000) <= answer)) (PreH12 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH13 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH14 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH15 : (SuffixContributionSum input (i + 1) answer)) ,
  (int64Array.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "suffix" ) )) # Int64 |-> ((suffix + (Znth i input (0 : Int)))))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i >= (0 : Int))) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= ((@Zlength Int) (input)))) (PreH5 : (((@Zlength Int) (input)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH7 : ((-1) <= i)) (PreH8 : (i < n)) (PreH9 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH10 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH11 : ((-10000000000000) <= answer)) (PreH12 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH13 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH14 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH15 : (SuffixContributionSum input (i + 1) answer)) ,
  (int64Array.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "suffix" ) )) # Int64 |-> ((suffix + (Znth i input (0 : Int)))))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
|--
  “ ((answer + (suffix + (Znth i input (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (answer + (suffix + (Znth i input (0 : Int))))) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : ((suffix + (Znth i input (0 : Int))) > (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i >= (0 : Int))) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH8 : ((-1) <= i)) (PreH9 : (i < n)) (PreH10 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH11 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH12 : ((-10000000000000) <= answer)) (PreH13 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH14 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH15 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH16 : (SuffixContributionSum input (i + 1) answer)) ,
  (int64Array.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "suffix" ) )) # Int64 |-> ((suffix + (Znth i input (0 : Int)))))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
|--
  “ ((answer + (suffix + (Znth i input (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (answer + (suffix + (Znth i input (0 : Int))))) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i >= (0 : Int))) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= ((@Zlength Int) (input)))) (PreH5 : (((@Zlength Int) (input)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH7 : ((-1) <= i)) (PreH8 : (i < n)) (PreH9 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH10 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH11 : ((-10000000000000) <= answer)) (PreH12 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH13 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH14 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH15 : (SuffixContributionSum input (i + 1) answer)) ,
  (int64Array.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "suffix" ) )) # Int64 |-> ((suffix + (Znth i input (0 : Int)))))
  ** ((( &( "answer" ) )) # Int64 |-> ((answer + (suffix + (Znth i input (0 : Int))))))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i >= (0 : Int))) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= ((@Zlength Int) (input)))) (PreH5 : (((@Zlength Int) (input)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH7 : ((-1) <= i)) (PreH8 : (i < n)) (PreH9 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH10 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH11 : ((-10000000000000) <= answer)) (PreH12 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH13 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH14 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH15 : (SuffixContributionSum input (i + 1) answer)) ,
  (int64Array.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "suffix" ) )) # Int64 |-> ((suffix + (Znth i input (0 : Int)))))
  ** ((( &( "answer" ) )) # Int64 |-> ((answer + (suffix + (Znth i input (0 : Int))))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : ((suffix + (Znth i input (0 : Int))) > (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i >= (0 : Int))) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH8 : ((-1) <= i)) (PreH9 : (i < n)) (PreH10 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH11 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH12 : ((-10000000000000) <= answer)) (PreH13 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH14 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH15 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH16 : (SuffixContributionSum input (i + 1) answer)) ,
  (int64Array.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "suffix" ) )) # Int64 |-> ((suffix + (Znth i input (0 : Int)))))
  ** ((( &( "answer" ) )) # Int64 |-> ((answer + (suffix + (Znth i input (0 : Int))))))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_14 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : ((suffix + (Znth i input (0 : Int))) > (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i >= (0 : Int))) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH8 : ((-1) <= i)) (PreH9 : (i < n)) (PreH10 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH11 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH12 : ((-10000000000000) <= answer)) (PreH13 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH14 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH15 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH16 : (SuffixContributionSum input (i + 1) answer)) ,
  (int64Array.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "suffix" ) )) # Int64 |-> ((suffix + (Znth i input (0 : Int)))))
  ** ((( &( "answer" ) )) # Int64 |-> ((answer + (suffix + (Znth i input (0 : Int))))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : ((suffix + (Znth i input (0 : Int))) <= (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i >= (0 : Int))) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH8 : ((-1) <= i)) (PreH9 : (i < n)) (PreH10 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH11 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH12 : ((-10000000000000) <= answer)) (PreH13 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH14 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH15 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH16 : (SuffixContributionSum input (i + 1) answer)) ,
  (int64Array.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "suffix" ) )) # Int64 |-> ((suffix + (Znth i input (0 : Int)))))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_16 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : ((suffix + (Znth i input (0 : Int))) <= (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i >= (0 : Int))) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH8 : ((-1) <= i)) (PreH9 : (i < n)) (PreH10 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH11 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH12 : ((-10000000000000) <= answer)) (PreH13 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH14 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH15 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH16 : (SuffixContributionSum input (i + 1) answer)) ,
  (int64Array.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "suffix" ) )) # Int64 |-> ((suffix + (Znth i input (0 : Int)))))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (1 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= 100000000)))) ,
  (int64Array.full a n input)
|--
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (1 <= ((@Zlength Int) (input))) ” &&
  “ (((@Zlength Int) (input)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000))) ” &&
  “ ((-1) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ (((-100000000) * ((n - (n - 1)) - 1)) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (100000000 * ((n - (n - 1)) - 1))) ” &&
  “ ((-10000000000000) <= (0 : Int)) ” &&
  “ (((0 : Int) <= (n - 1)) -> ((0 : Int) <= (0 : Int))) ” &&
  “ ((0 : Int) <= (((n - (n - 1)) - 1) * 10000000000000)) ” &&
  “ ((0 : Int) = (SuffixSum (input) (((n - 1) + 1)))) ” &&
  “ (SuffixContributionSum input ((n - 1) + 1) (0 : Int)) ”
  &&  (int64Array.full a n input)
) ∨
(
forall (input : (List Int)) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (1 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= 100000000)))) ,
  TT && emp 
|--
  “ (SuffixContributionSum input ((n - 1) + 1) (0 : Int)) ” &&
  “ ((0 : Int) = (SuffixSum (input) (((n - 1) + 1)))) ” &&
  “ (((-100000000) * ((n - (n - 1)) - 1)) <= (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (input : (List Int)) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (1 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= 100000000)))) ,
  (SuffixContributionSum input ((n - 1) + 1) (0 : Int))

noncomputable def solver_entail_wit_1_split_goal_2 : Prop :=
  forall (input : (List Int)) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (1 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= 100000000)))) ,
  ((0 : Int) = (SuffixSum (input) (((n - 1) + 1))))

noncomputable def solver_entail_wit_1_split_goal_3 : Prop :=
  forall (input : (List Int)) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (1 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= 100000000)))) ,
  (((-100000000) * ((n - (n - 1)) - 1)) <= (0 : Int))

noncomputable def solver_entail_wit_2_1 : Prop :=
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i >= (0 : Int))) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= ((@Zlength Int) (input)))) (PreH5 : (((@Zlength Int) (input)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH7 : ((-1) <= i)) (PreH8 : (i < n)) (PreH9 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH10 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH11 : ((-10000000000000) <= answer)) (PreH12 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH13 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH14 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH15 : (SuffixContributionSum input (i + 1) answer)) ,
  (int64Array.full a n input)
|--
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (1 <= ((@Zlength Int) (input))) ” &&
  “ (((@Zlength Int) (input)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000))) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ (((-100000000) * ((n - (i - 1)) - 1)) <= (suffix + (Znth i input (0 : Int)))) ” &&
  “ ((suffix + (Znth i input (0 : Int))) <= (100000000 * ((n - (i - 1)) - 1))) ” &&
  “ ((-10000000000000) <= (answer + (suffix + (Znth i input (0 : Int))))) ” &&
  “ (((0 : Int) <= (i - 1)) -> ((0 : Int) <= (answer + (suffix + (Znth i input (0 : Int)))))) ” &&
  “ ((answer + (suffix + (Znth i input (0 : Int)))) <= (((n - (i - 1)) - 1) * 10000000000000)) ” &&
  “ ((suffix + (Znth i input (0 : Int))) = (SuffixSum (input) (((i - 1) + 1)))) ” &&
  “ (SuffixContributionSum input ((i - 1) + 1) (answer + (suffix + (Znth i input (0 : Int))))) ”
  &&  (int64Array.full a n input)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i >= (0 : Int))) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= ((@Zlength Int) (input)))) (PreH5 : (((@Zlength Int) (input)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH7 : ((-1) <= i)) (PreH8 : (i < n)) (PreH9 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH10 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH11 : ((-10000000000000) <= answer)) (PreH12 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH13 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH14 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH15 : (SuffixContributionSum input (i + 1) answer)) ,
  TT && emp 
|--
  “ (SuffixContributionSum input (((0 : Int) - 1) + 1) (answer + (suffix + (Znth (0 : Int) input (0 : Int))))) ” &&
  “ ((suffix + (Znth (0 : Int) input (0 : Int))) = (SuffixSum (input) ((((0 : Int) - 1) + 1)))) ” &&
  “ (((-100000000) * ((n - ((0 : Int) - 1)) - 1)) <= (suffix + (Znth (0 : Int) input (0 : Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i >= (0 : Int))) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= ((@Zlength Int) (input)))) (PreH5 : (((@Zlength Int) (input)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH7 : ((-1) <= i)) (PreH8 : (i < n)) (PreH9 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH10 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH11 : ((-10000000000000) <= answer)) (PreH12 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH13 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH14 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH15 : (SuffixContributionSum input (i + 1) answer)) ,
  (SuffixContributionSum input (((0 : Int) - 1) + 1) (answer + (suffix + (Znth (0 : Int) input (0 : Int)))))

noncomputable def solver_entail_wit_2_1_split_goal_2 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i >= (0 : Int))) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= ((@Zlength Int) (input)))) (PreH5 : (((@Zlength Int) (input)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH7 : ((-1) <= i)) (PreH8 : (i < n)) (PreH9 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH10 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH11 : ((-10000000000000) <= answer)) (PreH12 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH13 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH14 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH15 : (SuffixContributionSum input (i + 1) answer)) ,
  ((suffix + (Znth (0 : Int) input (0 : Int))) = (SuffixSum (input) ((((0 : Int) - 1) + 1))))

noncomputable def solver_entail_wit_2_1_split_goal_3 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (i >= (0 : Int))) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= ((@Zlength Int) (input)))) (PreH5 : (((@Zlength Int) (input)) <= 100000)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH7 : ((-1) <= i)) (PreH8 : (i < n)) (PreH9 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH10 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH11 : ((-10000000000000) <= answer)) (PreH12 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH13 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH14 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH15 : (SuffixContributionSum input (i + 1) answer)) ,
  (((-100000000) * ((n - ((0 : Int) - 1)) - 1)) <= (suffix + (Znth (0 : Int) input (0 : Int))))

noncomputable def solver_entail_wit_2_2 : Prop :=
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : ((suffix + (Znth i input (0 : Int))) > (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i >= (0 : Int))) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH8 : ((-1) <= i)) (PreH9 : (i < n)) (PreH10 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH11 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH12 : ((-10000000000000) <= answer)) (PreH13 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH14 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH15 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH16 : (SuffixContributionSum input (i + 1) answer)) ,
  (int64Array.full a n input)
|--
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (1 <= ((@Zlength Int) (input))) ” &&
  “ (((@Zlength Int) (input)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000))) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ (((-100000000) * ((n - (i - 1)) - 1)) <= (suffix + (Znth i input (0 : Int)))) ” &&
  “ ((suffix + (Znth i input (0 : Int))) <= (100000000 * ((n - (i - 1)) - 1))) ” &&
  “ ((-10000000000000) <= (answer + (suffix + (Znth i input (0 : Int))))) ” &&
  “ (((0 : Int) <= (i - 1)) -> ((0 : Int) <= (answer + (suffix + (Znth i input (0 : Int)))))) ” &&
  “ ((answer + (suffix + (Znth i input (0 : Int)))) <= (((n - (i - 1)) - 1) * 10000000000000)) ” &&
  “ ((suffix + (Znth i input (0 : Int))) = (SuffixSum (input) (((i - 1) + 1)))) ” &&
  “ (SuffixContributionSum input ((i - 1) + 1) (answer + (suffix + (Znth i input (0 : Int))))) ”
  &&  (int64Array.full a n input)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : ((suffix + (Znth i input (0 : Int))) > (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i >= (0 : Int))) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH8 : ((-1) <= i)) (PreH9 : (i < n)) (PreH10 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH11 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH12 : ((-10000000000000) <= answer)) (PreH13 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH14 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH15 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH16 : (SuffixContributionSum input (i + 1) answer)) ,
  TT && emp 
|--
  “ (SuffixContributionSum input ((i - 1) + 1) (answer + (suffix + (Znth i input (0 : Int))))) ” &&
  “ ((suffix + (Znth i input (0 : Int))) = (SuffixSum (input) (((i - 1) + 1)))) ” &&
  “ (((-100000000) * ((n - (i - 1)) - 1)) <= (suffix + (Znth i input (0 : Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : ((suffix + (Znth i input (0 : Int))) > (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i >= (0 : Int))) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH8 : ((-1) <= i)) (PreH9 : (i < n)) (PreH10 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH11 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH12 : ((-10000000000000) <= answer)) (PreH13 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH14 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH15 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH16 : (SuffixContributionSum input (i + 1) answer)) ,
  (SuffixContributionSum input ((i - 1) + 1) (answer + (suffix + (Znth i input (0 : Int)))))

noncomputable def solver_entail_wit_2_2_split_goal_2 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : ((suffix + (Znth i input (0 : Int))) > (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i >= (0 : Int))) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH8 : ((-1) <= i)) (PreH9 : (i < n)) (PreH10 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH11 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH12 : ((-10000000000000) <= answer)) (PreH13 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH14 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH15 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH16 : (SuffixContributionSum input (i + 1) answer)) ,
  ((suffix + (Znth i input (0 : Int))) = (SuffixSum (input) (((i - 1) + 1))))

noncomputable def solver_entail_wit_2_2_split_goal_3 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : ((suffix + (Znth i input (0 : Int))) > (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i >= (0 : Int))) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH8 : ((-1) <= i)) (PreH9 : (i < n)) (PreH10 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH11 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH12 : ((-10000000000000) <= answer)) (PreH13 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH14 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH15 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH16 : (SuffixContributionSum input (i + 1) answer)) ,
  (((-100000000) * ((n - (i - 1)) - 1)) <= (suffix + (Znth i input (0 : Int))))

noncomputable def solver_entail_wit_2_3 : Prop :=
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : ((suffix + (Znth i input (0 : Int))) <= (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i >= (0 : Int))) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH8 : ((-1) <= i)) (PreH9 : (i < n)) (PreH10 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH11 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH12 : ((-10000000000000) <= answer)) (PreH13 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH14 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH15 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH16 : (SuffixContributionSum input (i + 1) answer)) ,
  (int64Array.full a n input)
|--
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (1 <= ((@Zlength Int) (input))) ” &&
  “ (((@Zlength Int) (input)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000))) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ (((-100000000) * ((n - (i - 1)) - 1)) <= (suffix + (Znth i input (0 : Int)))) ” &&
  “ ((suffix + (Znth i input (0 : Int))) <= (100000000 * ((n - (i - 1)) - 1))) ” &&
  “ ((-10000000000000) <= answer) ” &&
  “ (((0 : Int) <= (i - 1)) -> ((0 : Int) <= answer)) ” &&
  “ (answer <= (((n - (i - 1)) - 1) * 10000000000000)) ” &&
  “ ((suffix + (Znth i input (0 : Int))) = (SuffixSum (input) (((i - 1) + 1)))) ” &&
  “ (SuffixContributionSum input ((i - 1) + 1) answer) ”
  &&  (int64Array.full a n input)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : ((suffix + (Znth i input (0 : Int))) <= (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i >= (0 : Int))) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH8 : ((-1) <= i)) (PreH9 : (i < n)) (PreH10 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH11 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH12 : ((-10000000000000) <= answer)) (PreH13 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH14 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH15 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH16 : (SuffixContributionSum input (i + 1) answer)) ,
  TT && emp 
|--
  “ (SuffixContributionSum input ((i - 1) + 1) answer) ” &&
  “ ((suffix + (Znth i input (0 : Int))) = (SuffixSum (input) (((i - 1) + 1)))) ” &&
  “ (((-100000000) * ((n - (i - 1)) - 1)) <= (suffix + (Znth i input (0 : Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_3_split_goal_1 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : ((suffix + (Znth i input (0 : Int))) <= (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i >= (0 : Int))) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH8 : ((-1) <= i)) (PreH9 : (i < n)) (PreH10 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH11 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH12 : ((-10000000000000) <= answer)) (PreH13 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH14 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH15 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH16 : (SuffixContributionSum input (i + 1) answer)) ,
  (SuffixContributionSum input ((i - 1) + 1) answer)

noncomputable def solver_entail_wit_2_3_split_goal_2 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : ((suffix + (Znth i input (0 : Int))) <= (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i >= (0 : Int))) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH8 : ((-1) <= i)) (PreH9 : (i < n)) (PreH10 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH11 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH12 : ((-10000000000000) <= answer)) (PreH13 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH14 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH15 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH16 : (SuffixContributionSum input (i + 1) answer)) ,
  ((suffix + (Znth i input (0 : Int))) = (SuffixSum (input) (((i - 1) + 1))))

noncomputable def solver_entail_wit_2_3_split_goal_3 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : ((suffix + (Znth i input (0 : Int))) <= (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (i >= (0 : Int))) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH8 : ((-1) <= i)) (PreH9 : (i < n)) (PreH10 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH11 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH12 : ((-10000000000000) <= answer)) (PreH13 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH14 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH15 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH16 : (SuffixContributionSum input (i + 1) answer)) ,
  (((-100000000) * ((n - (i - 1)) - 1)) <= (suffix + (Znth i input (0 : Int))))

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (1 <= ((@Zlength Int) (input)))) (PreH4 : (((@Zlength Int) (input)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH9 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH10 : ((-10000000000000) <= answer)) (PreH11 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH12 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH13 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH14 : (SuffixContributionSum input (i + 1) answer)) ,
  (int64Array.full a n input)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P038_1903C_theofanis_nightmare_lib.Spec  input answer) ”
  &&  (int64Array.full a n input)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (1 <= ((@Zlength Int) (input)))) (PreH4 : (((@Zlength Int) (input)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH9 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH10 : ((-10000000000000) <= answer)) (PreH11 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH12 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH13 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH14 : (SuffixContributionSum input (i + 1) answer)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P038_1903C_theofanis_nightmare_lib.Spec  input answer) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 : Prop :=
  forall (input : (List Int)) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (1 <= ((@Zlength Int) (input)))) (PreH4 : (((@Zlength Int) (input)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH9 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH10 : ((-10000000000000) <= answer)) (PreH11 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH12 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH13 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH14 : (SuffixContributionSum input (i + 1) answer)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P038_1903C_theofanis_nightmare_lib.Spec  input answer)

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (suffix : Int) (answer : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (1 <= ((@Zlength Int) (input)))) (PreH4 : (((@Zlength Int) (input)) <= 100000)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000)))) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : (((-100000000) * ((n - i) - 1)) <= suffix)) (PreH9 : (suffix <= (100000000 * ((n - i) - 1)))) (PreH10 : ((-10000000000000) <= answer)) (PreH11 : (((0 : Int) <= i) -> ((0 : Int) <= answer))) (PreH12 : (answer <= (((n - i) - 1) * 10000000000000))) (PreH13 : (suffix = (SuffixSum (input) ((i + 1))))) (PreH14 : (SuffixContributionSum input (i + 1) answer)) ,
  (int64Array.full a n input)
|--
  “ (i >= (0 : Int)) ” &&
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (1 <= ((@Zlength Int) (input))) ” &&
  “ (((@Zlength Int) (input)) <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (input)))) -> (((-100000000) <= (Znth j input (0 : Int))) ∧ ((Znth j input (0 : Int)) <= 100000000))) ” &&
  “ ((-1) <= i) ” &&
  “ (i < n) ” &&
  “ (((-100000000) * ((n - i) - 1)) <= suffix) ” &&
  “ (suffix <= (100000000 * ((n - i) - 1))) ” &&
  “ ((-10000000000000) <= answer) ” &&
  “ (((0 : Int) <= i) -> ((0 : Int) <= answer)) ” &&
  “ (answer <= (((n - i) - 1) * 10000000000000)) ” &&
  “ (suffix = (SuffixSum (input) ((i + 1)))) ” &&
  “ (SuffixContributionSum input (i + 1) answer) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i input (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n input)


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
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2
  proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3
  proof_of_solver_return_wit_1 : solver_return_wit_1

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P038_1903C_theofanis_nightmare_goal
