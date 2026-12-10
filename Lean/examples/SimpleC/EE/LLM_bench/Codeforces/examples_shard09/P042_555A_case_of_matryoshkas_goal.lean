import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_lib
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
  forall (chains : (List (List Int))) (n : Int) (m : Int) (k : Int) (p : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> ((1 <= (Znth i (ChainLengths (chains)) (0 : Int))) ∧ ((Znth i (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH6 : (Pre n chains)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i (List.flatten (chains)) (0 : Int))) ∧ ((Znth i (List.flatten (chains)) (0 : Int)) <= n)))) (PreH8 : (k = ((@Zlength (List Int)) (chains)))) (PreH9 : (p = (usable_prefix (chains)))) ,
  ((( &( "ops" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** (intArray.full m k (ChainLengths (chains)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (chains : (List (List Int))) (n : Int) (m : Int) (k : Int) (p : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> ((1 <= (Znth i (ChainLengths (chains)) (0 : Int))) ∧ ((Znth i (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH6 : (Pre n chains)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i (List.flatten (chains)) (0 : Int))) ∧ ((Znth i (List.flatten (chains)) (0 : Int)) <= n)))) (PreH8 : (k = ((@Zlength (List Int)) (chains)))) (PreH9 : (p = (usable_prefix (chains)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "ops" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** (intArray.full m k (ChainLengths (chains)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (chains : (List (List Int))) (n : Int) (m : Int) (k : Int) (p : Int) (i : Int) (ops : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n)))) (PreH6 : (k = ((@Zlength (List Int)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))) ,
  (intArray.full m k (ChainLengths (chains)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ops" ) )) # Int64 |-> ((ops + ((Znth i (ChainLengths (chains)) (0 : Int)) - 1))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (chains : (List (List Int))) (n : Int) (m : Int) (k : Int) (p : Int) (i : Int) (ops : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n)))) (PreH6 : (k = ((@Zlength (List Int)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))) ,
  (intArray.full m k (ChainLengths (chains)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ops" ) )) # Int64 |-> ((ops + ((Znth i (ChainLengths (chains)) (0 : Int)) - 1))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (chains : (List (List Int))) (n : Int) (m : Int) (k : Int) (p : Int) (i : Int) (ops : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n)))) (PreH6 : (k = ((@Zlength (List Int)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))) ,
  (intArray.full m k (ChainLengths (chains)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ops" ) )) # Int64 |-> (ops))
|--
  “ ((ops + ((Znth i (ChainLengths (chains)) (0 : Int)) - 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (ops + ((Znth i (ChainLengths (chains)) (0 : Int)) - 1))) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (chains : (List (List Int))) (n : Int) (m : Int) (k : Int) (p : Int) (i : Int) (ops : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n)))) (PreH6 : (k = ((@Zlength (List Int)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))) ,
  (intArray.full m k (ChainLengths (chains)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ops" ) )) # Int64 |-> (ops))
|--
  “ (((Znth i (ChainLengths (chains)) (0 : Int)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i (ChainLengths (chains)) (0 : Int)) - 1)) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (chains : (List (List Int))) (n : Int) (m : Int) (k : Int) (p : Int) (i : Int) (ops : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n)))) (PreH6 : (k = ((@Zlength (List Int)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))) ,
  (intArray.full m k (ChainLengths (chains)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ops" ) )) # Int64 |-> (ops))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (chains : (List (List Int))) (n : Int) (m : Int) (k : Int) (p : Int) (i : Int) (ops : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n)))) (PreH6 : (k = ((@Zlength (List Int)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ops" ) )) # Int64 |-> (ops))
  ** (intArray.full m k (ChainLengths (chains)))
|--
  “ ((ops - (p - 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (ops - (p - 1))) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (chains : (List (List Int))) (n : Int) (m : Int) (k : Int) (p : Int) (i : Int) (ops : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n)))) (PreH6 : (k = ((@Zlength (List Int)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ops" ) )) # Int64 |-> (ops))
  ** (intArray.full m k (ChainLengths (chains)))
|--
  “ ((p - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p - 1)) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (chains : (List (List Int))) (n : Int) (m : Int) (k : Int) (p : Int) (i : Int) (ops : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n)))) (PreH6 : (k = ((@Zlength (List Int)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ops" ) )) # Int64 |-> (ops))
  ** (intArray.full m k (ChainLengths (chains)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (chains : (List (List Int))) (n : Int) (m : Int) (k : Int) (p : Int) (i : Int) (ops : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n)))) (PreH6 : (k = ((@Zlength (List Int)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ops" ) )) # Int64 |-> ((ops - (p - 1))))
  ** (intArray.full m k (ChainLengths (chains)))
|--
  “ (((ops - (p - 1)) + (n - p)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((ops - (p - 1)) + (n - p))) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (chains : (List (List Int))) (n : Int) (m : Int) (k : Int) (p : Int) (i : Int) (ops : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n)))) (PreH6 : (k = ((@Zlength (List Int)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Ptr |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ops" ) )) # Int64 |-> ((ops - (p - 1))))
  ** (intArray.full m k (ChainLengths (chains)))
|--
  “ ((n - p) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - p)) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (chains : (List (List Int))) (n : Int) (m : Int) (k : Int) (p : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> ((1 <= (Znth i (ChainLengths (chains)) (0 : Int))) ∧ ((Znth i (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH6 : (Pre n chains)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i (List.flatten (chains)) (0 : Int))) ∧ ((Znth i (List.flatten (chains)) (0 : Int)) <= n)))) (PreH8 : (k = ((@Zlength (List Int)) (chains)))) (PreH9 : (p = (usable_prefix (chains)))) ,
  (intArray.full m k (ChainLengths (chains)))
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (Pre n chains) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n))) ” &&
  “ (k = ((@Zlength (List Int)) (chains))) ” &&
  “ (p = (usable_prefix (chains))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= p) ” &&
  “ (p <= n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = (PrefixExtractionCost (chains) ((0 : Int)))) ”
  &&  (intArray.full m k (ChainLengths (chains)))
) ∨
(
forall (chains : (List (List Int))) (n : Int) (k : Int) (p : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> ((1 <= (Znth i (ChainLengths (chains)) (0 : Int))) ∧ ((Znth i (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH6 : (Pre n chains)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i (List.flatten (chains)) (0 : Int))) ∧ ((Znth i (List.flatten (chains)) (0 : Int)) <= n)))) (PreH8 : (k = ((@Zlength (List Int)) (chains)))) (PreH9 : (p = (usable_prefix (chains)))) ,
  TT && emp 
|--
  “ ((0 : Int) = (PrefixExtractionCost (chains) ((0 : Int)))) ” &&
  “ (p <= n) ” &&
  “ (1 <= p) ” &&
  “ (k <= n) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (chains : (List (List Int))) (n : Int) (k : Int) (p : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> ((1 <= (Znth i (ChainLengths (chains)) (0 : Int))) ∧ ((Znth i (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH6 : (Pre n chains)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i (List.flatten (chains)) (0 : Int))) ∧ ((Znth i (List.flatten (chains)) (0 : Int)) <= n)))) (PreH8 : (k = ((@Zlength (List Int)) (chains)))) (PreH9 : (p = (usable_prefix (chains)))) ,
  ((0 : Int) = (PrefixExtractionCost (chains) ((0 : Int))))

noncomputable def solver_entail_wit_1_split_goal_2 : Prop :=
  forall (chains : (List (List Int))) (n : Int) (k : Int) (p : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> ((1 <= (Znth i (ChainLengths (chains)) (0 : Int))) ∧ ((Znth i (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH6 : (Pre n chains)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i (List.flatten (chains)) (0 : Int))) ∧ ((Znth i (List.flatten (chains)) (0 : Int)) <= n)))) (PreH8 : (k = ((@Zlength (List Int)) (chains)))) (PreH9 : (p = (usable_prefix (chains)))) ,
  (p <= n)

noncomputable def solver_entail_wit_1_split_goal_3 : Prop :=
  forall (chains : (List (List Int))) (n : Int) (k : Int) (p : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> ((1 <= (Znth i (ChainLengths (chains)) (0 : Int))) ∧ ((Znth i (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH6 : (Pre n chains)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i (List.flatten (chains)) (0 : Int))) ∧ ((Znth i (List.flatten (chains)) (0 : Int)) <= n)))) (PreH8 : (k = ((@Zlength (List Int)) (chains)))) (PreH9 : (p = (usable_prefix (chains)))) ,
  (1 <= p)

noncomputable def solver_entail_wit_1_split_goal_4 : Prop :=
  forall (chains : (List (List Int))) (n : Int) (k : Int) (p : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> ((1 <= (Znth i (ChainLengths (chains)) (0 : Int))) ∧ ((Znth i (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH6 : (Pre n chains)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i (List.flatten (chains)) (0 : Int))) ∧ ((Znth i (List.flatten (chains)) (0 : Int)) <= n)))) (PreH8 : (k = ((@Zlength (List Int)) (chains)))) (PreH9 : (p = (usable_prefix (chains)))) ,
  (k <= n)

noncomputable def solver_entail_wit_2 : Prop :=
  (
forall (chains : (List (List Int))) (n : Int) (m : Int) (k : Int) (p : Int) (i : Int) (ops : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n)))) (PreH6 : (k = ((@Zlength (List Int)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))) ,
  (intArray.full m k (ChainLengths (chains)))
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (Pre n chains) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n))) ” &&
  “ (k = ((@Zlength (List Int)) (chains))) ” &&
  “ (p = (usable_prefix (chains))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= p) ” &&
  “ (p <= n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= k) ” &&
  “ ((0 : Int) <= (ops + ((Znth i (ChainLengths (chains)) (0 : Int)) - 1))) ” &&
  “ ((ops + ((Znth i (ChainLengths (chains)) (0 : Int)) - 1)) <= n) ” &&
  “ ((ops + ((Znth i (ChainLengths (chains)) (0 : Int)) - 1)) = (PrefixExtractionCost (chains) ((i + 1)))) ”
  &&  (intArray.full m k (ChainLengths (chains)))
) ∨
(
forall (chains : (List (List Int))) (n : Int) (k : Int) (p : Int) (i : Int) (ops : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n)))) (PreH6 : (k = ((@Zlength (List Int)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))) ,
  TT && emp 
|--
  “ ((ops + ((Znth i (ChainLengths (chains)) (0 : Int)) - 1)) = (PrefixExtractionCost (chains) ((i + 1)))) ” &&
  “ ((ops + ((Znth i (ChainLengths (chains)) (0 : Int)) - 1)) <= n) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 : Prop :=
  forall (chains : (List (List Int))) (n : Int) (k : Int) (p : Int) (i : Int) (ops : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n)))) (PreH6 : (k = ((@Zlength (List Int)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))) ,
  ((ops + ((Znth i (ChainLengths (chains)) (0 : Int)) - 1)) = (PrefixExtractionCost (chains) ((i + 1))))

noncomputable def solver_entail_wit_2_split_goal_2 : Prop :=
  forall (chains : (List (List Int))) (n : Int) (k : Int) (p : Int) (i : Int) (ops : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n)))) (PreH6 : (k = ((@Zlength (List Int)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))) ,
  ((ops + ((Znth i (ChainLengths (chains)) (0 : Int)) - 1)) <= n)

noncomputable def solver_entail_wit_3 : Prop :=
  (
forall (chains : (List (List Int))) (n : Int) (m : Int) (k : Int) (p : Int) (i : Int) (ops : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n)))) (PreH6 : (k = ((@Zlength (List Int)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))) ,
  (intArray.full m k (ChainLengths (chains)))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_lib.Spec  n chains ((ops - (p - 1)) + (n - p))) ”
  &&  (intArray.full m k (ChainLengths (chains)))
) ∨
(
forall (chains : (List (List Int))) (n : Int) (k : Int) (p : Int) (i : Int) (ops : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n)))) (PreH6 : (k = ((@Zlength (List Int)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_lib.Spec  n chains ((ops - (p - 1)) + (n - p))) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 : Prop :=
  forall (chains : (List (List Int))) (n : Int) (k : Int) (p : Int) (i : Int) (ops : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n)))) (PreH6 : (k = ((@Zlength (List Int)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_lib.Spec  n chains ((ops - (p - 1)) + (n - p)))

noncomputable def solver_return_wit_1 : Prop :=
  forall (chains : (List (List Int))) (n : Int) (m : Int) (k : Int) (ops : Int) ,
forall (PreH1 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_lib.Spec  n chains ops)) ,
  (intArray.full m k (ChainLengths (chains)))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_lib.Spec  n chains ops) ”
  &&  (intArray.full m k (ChainLengths (chains)))

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (chains : (List (List Int))) (n : Int) (m : Int) (k : Int) (p : Int) (i : Int) (ops : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n)))) (PreH6 : (k = ((@Zlength (List Int)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= k)) (PreH15 : ((0 : Int) <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))) ,
  (intArray.full m k (ChainLengths (chains)))
|--
  “ (i < k) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (Pre n chains) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j (List.flatten (chains)) (0 : Int))) ∧ ((Znth j (List.flatten (chains)) (0 : Int)) <= n))) ” &&
  “ (k = ((@Zlength (List Int)) (chains))) ” &&
  “ (p = (usable_prefix (chains))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= p) ” &&
  “ (p <= n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) (0 : Int))) ∧ ((Znth j (ChainLengths (chains)) (0 : Int)) <= n))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= k) ” &&
  “ ((0 : Int) <= ops) ” &&
  “ (ops <= n) ” &&
  “ (ops = (PrefixExtractionCost (chains) (i))) ”
  &&  (((m + (i * sizeof(INT)))) # Int |-> ((Znth i (ChainLengths (chains)) (0 : Int))))
  ** (intArray.missing_i m i (0 : Int) k (ChainLengths (chains)))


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
  proof_of_solver_return_wit_1 : solver_return_wit_1
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2 : solver_entail_wit_2
  proof_of_solver_entail_wit_3 : solver_entail_wit_3

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_goal
