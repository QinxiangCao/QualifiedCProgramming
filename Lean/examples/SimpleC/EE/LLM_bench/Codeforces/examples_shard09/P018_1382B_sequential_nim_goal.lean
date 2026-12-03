import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_lib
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
  forall (piles : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (piles)))) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n piles)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (piles)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1))) ,
  (intArray.full a n piles)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : ((Znth c piles (0 : Int)) = 1)) (PreH2 : (c < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1))) ,
  (intArray.full a n piles)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((c + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + 1)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c = n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (piles)))) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= n)) (PreH7 : (LeadingOnes piles c)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n piles)
|--
  “ ((n ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c = n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (piles)))) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= n)) (PreH7 : (LeadingOnes piles c)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n piles)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c = n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (piles)))) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= n)) (PreH7 : (LeadingOnes piles c)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n piles)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (piles)))) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= n)) (PreH7 : (LeadingOnes piles c)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n piles)
|--
  “ ((c ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (piles)))) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= n)) (PreH7 : (LeadingOnes piles c)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n piles)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (piles)))) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= n)) (PreH7 : (LeadingOnes piles c)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n piles)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (piles : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (piles)))) ,
  (intArray.full a n piles)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (piles))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (0 : Int))) -> ((Znth i piles (0 : Int)) = 1)) ”
  &&  (intArray.full a n piles)
) ∨
(
forall (piles : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (piles)))) ,
  TT && emp 
|--
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (0 : Int))) -> ((Znth i piles (0 : Int)) = 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (piles : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (piles)))) ,
  forall (i : Int), ((((0 : Int) <= i) ∧ (i < (0 : Int))) -> ((Znth i piles (0 : Int)) = 1))

noncomputable def solver_entail_wit_2 : Prop :=
  (
forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : ((Znth c piles (0 : Int)) = 1)) (PreH2 : (c < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1))) ,
  (intArray.full a n piles)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (piles))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (c + 1))) -> ((Znth i piles (0 : Int)) = 1)) ”
  &&  (intArray.full a n piles)
) ∨
(
forall (piles : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : ((Znth c piles (0 : Int)) = 1)) (PreH2 : (c < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1))) ,
  TT && emp 
|--
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (c + 1))) -> ((Znth i piles (0 : Int)) = 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 : Prop :=
  forall (piles : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : ((Znth c piles (0 : Int)) = 1)) (PreH2 : (c < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1))) ,
  forall (i : Int), ((((0 : Int) <= i) ∧ (i < (c + 1))) -> ((Znth i piles (0 : Int)) = 1))

noncomputable def solver_entail_wit_3_1 : Prop :=
  (
forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (piles)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1))) ,
  (intArray.full a n piles)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (piles))) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= n) ” &&
  “ (LeadingOnes piles c) ”
  &&  (intArray.full a n piles)
) ∨
(
forall (piles : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : (c >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (piles)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1))) ,
  TT && emp 
|--
  “ (LeadingOnes piles c) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_1_split_goal_1 : Prop :=
  forall (piles : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : (c >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (piles)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1))) ,
  (LeadingOnes piles c)

noncomputable def solver_entail_wit_3_2 : Prop :=
  (
forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : ((Znth c piles (0 : Int)) ≠ 1)) (PreH2 : (c < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1))) ,
  (intArray.full a n piles)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (piles))) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= n) ” &&
  “ (LeadingOnes piles c) ”
  &&  (intArray.full a n piles)
) ∨
(
forall (piles : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : ((Znth c piles (0 : Int)) ≠ 1)) (PreH2 : (c < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1))) ,
  TT && emp 
|--
  “ (LeadingOnes piles c) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_2_split_goal_1 : Prop :=
  forall (piles : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : ((Znth c piles (0 : Int)) ≠ 1)) (PreH2 : (c < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1))) ,
  (LeadingOnes piles c)

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : ((Z.rem c 2) ≠ (0 : Int))) (PreH2 : (c ≠ n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : (LeadingOnes piles c)) ,
  (intArray.full a n piles)
|--
  EX out : Int,
  “ (Spec piles out) ” &&
  “ (SolverReturnBridge out (0 : Int)) ”
  &&  (intArray.full a n piles)
) ∨
(
forall (piles : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : ((Z.rem c 2) ≠ (0 : Int))) (PreH2 : (c ≠ n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : (LeadingOnes piles c)) ,
  TT && emp 
|--
  EX out : Int,
  “ (Spec piles out) ” &&
  “ (SolverReturnBridge out (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_2 : Prop :=
  (
forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : ((Z.rem c 2) = (0 : Int))) (PreH2 : (c ≠ n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : (LeadingOnes piles c)) ,
  (intArray.full a n piles)
|--
  EX out : Int,
  “ (Spec piles out) ” &&
  “ (SolverReturnBridge out 1) ”
  &&  (intArray.full a n piles)
) ∨
(
forall (piles : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : ((Z.rem c 2) = (0 : Int))) (PreH2 : (c ≠ n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : (LeadingOnes piles c)) ,
  TT && emp 
|--
  EX out : Int,
  “ (Spec piles out) ” &&
  “ (SolverReturnBridge out 1) ”
  &&  emp
)

noncomputable def solver_return_wit_3 : Prop :=
  (
forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : ((Z.rem n 2) ≠ 1)) (PreH2 : (c = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : (LeadingOnes piles c)) ,
  (intArray.full a n piles)
|--
  EX out : Int,
  “ (Spec piles out) ” &&
  “ (SolverReturnBridge out (0 : Int)) ”
  &&  (intArray.full a n piles)
) ∨
(
forall (piles : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : ((Z.rem n 2) ≠ 1)) (PreH2 : (c = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : (LeadingOnes piles c)) ,
  TT && emp 
|--
  EX out : Int,
  “ (Spec piles out) ” &&
  “ (SolverReturnBridge out (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_4 : Prop :=
  (
forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : ((Z.rem n 2) = 1)) (PreH2 : (c = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : (LeadingOnes piles c)) ,
  (intArray.full a n piles)
|--
  EX out : Int,
  “ (Spec piles out) ” &&
  “ (SolverReturnBridge out 1) ”
  &&  (intArray.full a n piles)
) ∨
(
forall (piles : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : ((Z.rem n 2) = 1)) (PreH2 : (c = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : (LeadingOnes piles c)) ,
  TT && emp 
|--
  EX out : Int,
  “ (Spec piles out) ” &&
  “ (SolverReturnBridge out 1) ”
  &&  emp
)

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (piles)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1))) ,
  (intArray.full a n piles)
|--
  “ (c < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (piles))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1)) ”
  &&  (((a + (c * sizeof(INT)))) # Int |-> ((Znth c piles (0 : Int))))
  ** (intArray.missing_i a c (0 : Int) n piles)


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
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2 : solver_entail_wit_2
  proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1
  proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2
  proof_of_solver_return_wit_1 : solver_return_wit_1
  proof_of_solver_return_wit_2 : solver_return_wit_2
  proof_of_solver_return_wit_3 : solver_return_wit_3
  proof_of_solver_return_wit_4 : solver_return_wit_4

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_goal
