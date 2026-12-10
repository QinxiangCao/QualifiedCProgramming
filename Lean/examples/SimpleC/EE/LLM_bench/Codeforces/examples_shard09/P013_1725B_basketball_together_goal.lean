import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_lib
import AUXLib.MonotonicList

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_lib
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
  forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation powers l1)) (PreH2 : ( AUXLib.mono_noninc  l1)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i powers (0 : Int))) ∧ ((Znth i powers (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (powers)))) ,
  ((( &( "wins" ) )) # Int |->_)
  ** (intArray.full p n l1)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation powers l1)) (PreH2 : ( AUXLib.mono_noninc  l1)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i powers (0 : Int))) ∧ ((Znth i powers (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (powers)))) ,
  ((( &( "used" ) )) # Int64 |->_)
  ** ((( &( "wins" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full p n l1)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation powers l1)) (PreH2 : ( AUXLib.mono_noninc  l1)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i powers (0 : Int))) ∧ ((Znth i powers (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (powers)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "used" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "wins" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full p n l1)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  (
forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation powers sorted)) (PreH9 : ( AUXLib.mono_noninc  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used)) ,
  (intArray.full p n sorted)
  ** ((( &( "need" ) )) # Int64 |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "wins" ) )) # Int |-> (wins))
  ** ((( &( "used" ) )) # Int64 |-> (used))
|--
  “ (((Z.quot d (Znth i sorted (0 : Int))) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.quot d (Znth i sorted (0 : Int))) + 1)) ”
) ∨
(
forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation powers sorted)) (PreH9 : ( AUXLib.mono_noninc  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used)) ,
  (intArray.full p n sorted)
  ** ((( &( "need" ) )) # Int64 |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "wins" ) )) # Int |-> (wins))
  ** ((( &( "used" ) )) # Int64 |-> (used))
|--
  “ (((Z.quot d (Znth i sorted (0 : Int))) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.quot d (Znth i sorted (0 : Int))) + 1)) ”
)

noncomputable def solver_safety_wit_4_split_goal_1 : Prop :=
  forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation powers sorted)) (PreH9 : ( AUXLib.mono_noninc  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used)) ,
  (intArray.full p n sorted)
  ** ((( &( "need" ) )) # Int64 |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "wins" ) )) # Int |-> (wins))
  ** ((( &( "used" ) )) # Int64 |-> (used))
|--
  “ (((Z.quot d (Znth i sorted (0 : Int))) + 1) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_4_split_goal_2 : Prop :=
  forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation powers sorted)) (PreH9 : ( AUXLib.mono_noninc  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used)) ,
  (intArray.full p n sorted)
  ** ((( &( "need" ) )) # Int64 |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "wins" ) )) # Int |-> (wins))
  ** ((( &( "used" ) )) # Int64 |-> (used))
|--
  “ ((-9223372036854775808) <= ((Z.quot d (Znth i sorted (0 : Int))) + 1)) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation powers sorted)) (PreH9 : ( AUXLib.mono_noninc  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used)) ,
  (intArray.full p n sorted)
  ** ((( &( "need" ) )) # Int64 |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "wins" ) )) # Int |-> (wins))
  ** ((( &( "used" ) )) # Int64 |-> (used))
|--
  “ ((d ≠ (-9223372036854775808)) ∨ ((Znth i sorted (0 : Int)) ≠ (-1))) ” &&
  “ ((Znth i sorted (0 : Int)) ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation powers sorted)) (PreH9 : ( AUXLib.mono_noninc  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used)) ,
  (intArray.full p n sorted)
  ** ((( &( "need" ) )) # Int64 |->_)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "wins" ) )) # Int |-> (wins))
  ** ((( &( "used" ) )) # Int64 |-> (used))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 : Prop :=
  (
forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation powers sorted)) (PreH9 : ( AUXLib.mono_noninc  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used)) ,
  (intArray.full p n sorted)
  ** ((( &( "need" ) )) # Int64 |-> (((Z.quot d (Znth i sorted (0 : Int))) + 1)))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "wins" ) )) # Int |-> (wins))
  ** ((( &( "used" ) )) # Int64 |-> (used))
|--
  “ ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (used + ((Z.quot d (Znth i sorted (0 : Int))) + 1))) ”
) ∨
(
forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation powers sorted)) (PreH9 : ( AUXLib.mono_noninc  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used)) ,
  (intArray.full p n sorted)
  ** ((( &( "need" ) )) # Int64 |-> (((Z.quot d (Znth i sorted (0 : Int))) + 1)))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "wins" ) )) # Int |-> (wins))
  ** ((( &( "used" ) )) # Int64 |-> (used))
|--
  “ ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (used + ((Z.quot d (Znth i sorted (0 : Int))) + 1))) ”
)

noncomputable def solver_safety_wit_7_split_goal_1 : Prop :=
  forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation powers sorted)) (PreH9 : ( AUXLib.mono_noninc  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used)) ,
  (intArray.full p n sorted)
  ** ((( &( "need" ) )) # Int64 |-> (((Z.quot d (Znth i sorted (0 : Int))) + 1)))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "wins" ) )) # Int |-> (wins))
  ** ((( &( "used" ) )) # Int64 |-> (used))
|--
  “ ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_7_split_goal_2 : Prop :=
  forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation powers sorted)) (PreH9 : ( AUXLib.mono_noninc  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used)) ,
  (intArray.full p n sorted)
  ** ((( &( "need" ) )) # Int64 |-> (((Z.quot d (Znth i sorted (0 : Int))) + 1)))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "wins" ) )) # Int |-> (wins))
  ** ((( &( "used" ) )) # Int64 |-> (used))
|--
  “ ((-9223372036854775808) <= (used + ((Z.quot d (Znth i sorted (0 : Int))) + 1))) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) <= n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation powers sorted)) (PreH10 : ( AUXLib.mono_noninc  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : ((0 : Int) <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used)) ,
  (intArray.full p n sorted)
  ** ((( &( "need" ) )) # Int64 |-> (((Z.quot d (Znth i sorted (0 : Int))) + 1)))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "wins" ) )) # Int |-> (wins))
  ** ((( &( "used" ) )) # Int64 |-> (used))
|--
  “ ((wins + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (wins + 1)) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) <= n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation powers sorted)) (PreH10 : ( AUXLib.mono_noninc  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : ((0 : Int) <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used)) ,
  (intArray.full p n sorted)
  ** ((( &( "need" ) )) # Int64 |-> (((Z.quot d (Znth i sorted (0 : Int))) + 1)))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "wins" ) )) # Int |-> (wins))
  ** ((( &( "used" ) )) # Int64 |-> (used))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) <= n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation powers sorted)) (PreH10 : ( AUXLib.mono_noninc  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : ((0 : Int) <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used)) ,
  (intArray.full p n sorted)
  ** ((( &( "need" ) )) # Int64 |-> (((Z.quot d (Znth i sorted (0 : Int))) + 1)))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "wins" ) )) # Int |-> ((wins + 1)))
  ** ((( &( "used" ) )) # Int64 |-> (used))
|--
  “ ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (used + ((Z.quot d (Znth i sorted (0 : Int))) + 1))) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) <= n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation powers sorted)) (PreH10 : ( AUXLib.mono_noninc  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : ((0 : Int) <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used)) ,
  (intArray.full p n sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "wins" ) )) # Int |-> ((wins + 1)))
  ** ((( &( "used" ) )) # Int64 |-> ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) <= n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation powers sorted)) (PreH10 : ( AUXLib.mono_noninc  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : ((0 : Int) <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used)) ,
  (intArray.full p n sorted)
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "wins" ) )) # Int |-> ((wins + 1)))
  ** ((( &( "used" ) )) # Int64 |-> ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation powers l1)) (PreH2 : ( AUXLib.mono_noninc  l1)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i powers (0 : Int))) ∧ ((Znth i powers (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (powers)))) ,
  (intArray.full p n l1)
|--
  EX sorted : (List Int),
  “ (1 <= d) ” &&
  “ (d <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation powers sorted) ” &&
  “ ( AUXLib.mono_noninc  sorted) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (BasketballGreedyPrefix sorted d (0 : Int) (0 : Int)) ”
  &&  (intArray.full p n sorted)
) ∨
(
forall (powers : (List Int)) (n : Int) (d : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation powers l1)) (PreH2 : ( AUXLib.mono_noninc  l1)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i powers (0 : Int))) ∧ ((Znth i powers (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (powers)))) ,
  TT && emp 
|--
  “ (BasketballGreedyPrefix l1 d (0 : Int) (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (l1)) = n) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (powers : (List Int)) (n : Int) (d : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation powers l1)) (PreH2 : ( AUXLib.mono_noninc  l1)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i powers (0 : Int))) ∧ ((Znth i powers (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (powers)))) ,
  (BasketballGreedyPrefix l1 d (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_1_split_goal_2 : Prop :=
  forall (powers : (List Int)) (n : Int) (d : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation powers l1)) (PreH2 : ( AUXLib.mono_noninc  l1)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i powers (0 : Int))) ∧ ((Znth i powers (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (powers)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k l1 (0 : Int))) ∧ ((Znth k l1 (0 : Int)) <= 1000000000)))

noncomputable def solver_entail_wit_1_split_goal_3 : Prop :=
  forall (powers : (List Int)) (n : Int) (d : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation powers l1)) (PreH2 : ( AUXLib.mono_noninc  l1)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i powers (0 : Int))) ∧ ((Znth i powers (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (powers)))) ,
  (((@Zlength Int) (l1)) = n)

noncomputable def solver_entail_wit_2 : Prop :=
  (
forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) > n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation powers sorted)) (PreH10 : ( AUXLib.mono_noninc  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : ((0 : Int) <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used)) ,
  (intArray.full p n sorted)
|--
  EX sorted_2 : (List Int),
  “ (1 <= d) ” &&
  “ (d <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted_2 (0 : Int))) ∧ ((Znth k sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation powers sorted_2) ” &&
  “ ( AUXLib.mono_noninc  sorted_2) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (wins = i) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= n) ” &&
  “ (((Z.quot d (Znth i sorted (0 : Int))) + 1) = ((Z.quot d ((@Znth Int) (i) (sorted_2) ((0 : Int)))) + 1)) ” &&
  “ ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) > n) ” &&
  “ (BasketballGreedyPrefix sorted_2 d i used) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_lib.Spec  d powers wins) ”
  &&  (intArray.full p n sorted_2)
) ∨
(
forall (powers : (List Int)) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) > n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation powers sorted)) (PreH10 : ( AUXLib.mono_noninc  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : ((0 : Int) <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_lib.Spec  d powers i) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 : Prop :=
  forall (powers : (List Int)) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) > n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation powers sorted)) (PreH10 : ( AUXLib.mono_noninc  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : ((0 : Int) <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_lib.Spec  d powers i)

noncomputable def solver_entail_wit_3 : Prop :=
  (
forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) <= n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation powers sorted)) (PreH10 : ( AUXLib.mono_noninc  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : ((0 : Int) <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used)) ,
  (intArray.full p n sorted)
|--
  EX sorted_2 : (List Int),
  “ (1 <= d) ” &&
  “ (d <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted_2 (0 : Int))) ∧ ((Znth k sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation powers sorted_2) ” &&
  “ ( AUXLib.mono_noninc  sorted_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((wins + 1) = (i + 1)) ” &&
  “ ((0 : Int) <= (used + ((Z.quot d (Znth i sorted (0 : Int))) + 1))) ” &&
  “ ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) <= n) ” &&
  “ (BasketballGreedyPrefix sorted_2 d (i + 1) (used + ((Z.quot d (Znth i sorted (0 : Int))) + 1))) ”
  &&  (intArray.full p n sorted_2)
) ∨
(
forall (powers : (List Int)) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) <= n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation powers sorted)) (PreH10 : ( AUXLib.mono_noninc  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : ((0 : Int) <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used)) ,
  TT && emp 
|--
  “ (BasketballGreedyPrefix sorted d (i + 1) (used + ((Z.quot d (Znth i sorted (0 : Int))) + 1))) ” &&
  “ ((0 : Int) <= (used + ((Z.quot d (Znth i sorted (0 : Int))) + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 : Prop :=
  forall (powers : (List Int)) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) <= n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation powers sorted)) (PreH10 : ( AUXLib.mono_noninc  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : ((0 : Int) <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used)) ,
  (BasketballGreedyPrefix sorted d (i + 1) (used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)))

noncomputable def solver_entail_wit_3_split_goal_2 : Prop :=
  forall (powers : (List Int)) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : ((used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)) <= n)) (PreH2 : (i < n)) (PreH3 : (1 <= d)) (PreH4 : (d <= 1000000000)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation powers sorted)) (PreH10 : ( AUXLib.mono_noninc  sorted)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (wins = i)) (PreH14 : ((0 : Int) <= used)) (PreH15 : (used <= n)) (PreH16 : (BasketballGreedyPrefix sorted d i used)) ,
  ((0 : Int) <= (used + ((Z.quot d (Znth i sorted (0 : Int))) + 1)))

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation powers sorted)) (PreH9 : ( AUXLib.mono_noninc  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used)) ,
  (intArray.full p n sorted)
|--
  EX p_after : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_lib.Spec  d powers wins) ” &&
  “ (Permutation powers p_after) ”
  &&  (intArray.full p n p_after)
) ∨
(
forall (powers : (List Int)) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation powers sorted)) (PreH9 : ( AUXLib.mono_noninc  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_lib.Spec  d powers i) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 : Prop :=
  forall (powers : (List Int)) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation powers sorted)) (PreH9 : ( AUXLib.mono_noninc  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_lib.Spec  d powers i)

noncomputable def solver_return_wit_2 : Prop :=
  forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) (need : Int) ,
forall (PreH1 : (1 <= d)) (PreH2 : (d <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH7 : (Permutation powers sorted)) (PreH8 : ( AUXLib.mono_noninc  sorted)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (wins = i)) (PreH12 : ((0 : Int) <= used)) (PreH13 : (used <= n)) (PreH14 : (need = ((Z.quot d ((@Znth Int) (i) (sorted) ((0 : Int)))) + 1))) (PreH15 : ((used + need) > n)) (PreH16 : (BasketballGreedyPrefix sorted d i used)) (PreH17 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_lib.Spec  d powers wins)) ,
  (intArray.full p n sorted)
|--
  EX p_after : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_lib.Spec  d powers wins) ” &&
  “ (Permutation powers p_after) ”
  &&  (intArray.full p n p_after)

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) ,
forall (PreH1 : (1 <= d)) (PreH2 : (d <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i powers (0 : Int))) ∧ ((Znth i powers (0 : Int)) <= 1000000000)))) (PreH6 : (n = ((@Zlength Int) (powers)))) ,
  (intArray.full p n powers)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= d) ” &&
  “ (d <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i powers (0 : Int))) ∧ ((Znth i powers (0 : Int)) <= 1000000000))) ” &&
  “ (n = ((@Zlength Int) (powers))) ”
  &&  (intArray.full p n powers)

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (powers : (List Int)) (p : Int) (n : Int) (d : Int) (sorted : (List Int)) (i : Int) (wins : Int) (used : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= d)) (PreH3 : (d <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000)))) (PreH8 : (Permutation powers sorted)) (PreH9 : ( AUXLib.mono_noninc  sorted)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (wins = i)) (PreH13 : ((0 : Int) <= used)) (PreH14 : (used <= n)) (PreH15 : (BasketballGreedyPrefix sorted d i used)) ,
  (intArray.full p n sorted)
|--
  “ (i < n) ” &&
  “ (1 <= d) ” &&
  “ (d <= 1000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation powers sorted) ” &&
  “ ( AUXLib.mono_noninc  sorted) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (wins = i) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= n) ” &&
  “ (BasketballGreedyPrefix sorted d i used) ”
  &&  (((p + (i * sizeof(INT)))) # Int |-> ((Znth i sorted (0 : Int))))
  ** (intArray.missing_i p i (0 : Int) n sorted)


structure VC_Correct : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1
  proof_of_solver_safety_wit_2 : solver_safety_wit_2
  proof_of_solver_safety_wit_3 : solver_safety_wit_3
  proof_of_solver_safety_wit_5 : solver_safety_wit_5
  proof_of_solver_safety_wit_6 : solver_safety_wit_6
  proof_of_solver_safety_wit_8 : solver_safety_wit_8
  proof_of_solver_safety_wit_9 : solver_safety_wit_9
  proof_of_solver_safety_wit_10 : solver_safety_wit_10
  proof_of_solver_safety_wit_11 : solver_safety_wit_11
  proof_of_solver_safety_wit_12 : solver_safety_wit_12
  proof_of_solver_return_wit_2 : solver_return_wit_2
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2
  proof_of_solver_safety_wit_4 : solver_safety_wit_4
  proof_of_solver_safety_wit_7 : solver_safety_wit_7
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2 : solver_entail_wit_2
  proof_of_solver_entail_wit_3 : solver_entail_wit_3
  proof_of_solver_return_wit_1 : solver_return_wit_1

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_goal
