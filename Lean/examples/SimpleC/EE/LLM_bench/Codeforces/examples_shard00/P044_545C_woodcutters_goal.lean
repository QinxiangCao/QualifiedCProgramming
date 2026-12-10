import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib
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
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (1 <= ((@Zlength (Int × Int)) (trees)))) (PreH2 : (((@Zlength (Int × Int)) (trees)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (trees)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth i trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth i trees __default))) <= 1000000000))))) (PreH4 : (Pre trees)) (PreH5 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH6 : (((@Zlength Int) (positions)) = n)) (PreH7 : (((@Zlength Int) (heights)) = n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((@Prod.fst Int Int) ((Znth i trees __default))) = (Znth i positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i trees __default))) = (Znth i heights (0 : Int)))))) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full x n positions)
  ** (int64Array.full h n heights)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (n > 2)) (PreH2 : (1 <= ((@Zlength (Int × Int)) (trees)))) (PreH3 : (((@Zlength (Int × Int)) (trees)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (trees)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth i trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth i trees __default))) <= 1000000000))))) (PreH5 : (Pre trees)) (PreH6 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((@Prod.fst Int Int) ((Znth i trees __default))) = (Znth i positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i trees __default))) = (Znth i heights (0 : Int)))))) ,
  ((( &( "answer" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full x n positions)
  ** (int64Array.full h n heights)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (n > 2)) (PreH2 : (1 <= ((@Zlength (Int × Int)) (trees)))) (PreH3 : (((@Zlength (Int × Int)) (trees)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (trees)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth i trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth i trees __default))) <= 1000000000))))) (PreH5 : (Pre trees)) (PreH6 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((@Prod.fst Int Int) ((Znth i trees __default))) = (Znth i positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i trees __default))) = (Znth i heights (0 : Int)))))) ,
  ((( &( "occupied" ) )) # Int64 |->_)
  ** ((( &( "answer" ) )) # Int |-> (2))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full x n positions)
  ** (int64Array.full h n heights)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (n > 2)) (PreH2 : (1 <= ((@Zlength (Int × Int)) (trees)))) (PreH3 : (((@Zlength (Int × Int)) (trees)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (trees)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth i trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth i trees __default))) <= 1000000000))))) (PreH5 : (Pre trees)) (PreH6 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((@Prod.fst Int Int) ((Znth i trees __default))) = (Znth i positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i trees __default))) = (Znth i heights (0 : Int)))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (int64Array.full x n positions)
  ** ((( &( "occupied" ) )) # Int64 |-> ((Znth (0 : Int) positions (0 : Int))))
  ** ((( &( "answer" ) )) # Int |-> (2))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full h n heights)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (positions)) = n)) (PreH5 : (((@Zlength Int) (heights)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH7 : (Pre trees)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH9 : (1 <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (2 <= answer)) (PreH12 : (answer <= (i + 1))) (PreH13 : (PrefixFellingState trees i occupied answer)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "occupied" ) )) # Int64 |-> (occupied))
  ** (int64Array.full x n positions)
  ** (int64Array.full h n heights)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH2 : (3 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (positions)) = n)) (PreH5 : (((@Zlength Int) (heights)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH7 : (Pre trees)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH9 : (1 <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (2 <= answer)) (PreH12 : (answer <= (i + 1))) (PreH13 : (PrefixFellingState trees i occupied answer)) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "occupied" ) )) # Int64 |-> (occupied))
  ** (int64Array.full x n positions)
  ** (int64Array.full h n heights)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 : Prop :=
  (
forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (positions)) = n)) (PreH6 : (((@Zlength Int) (heights)) = n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH8 : (Pre trees)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH10 : (1 <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (2 <= answer)) (PreH13 : (answer <= (i + 1))) (PreH14 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full h n heights)
  ** (int64Array.full x n positions)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "occupied" ) )) # Int64 |-> (occupied))
|--
  “ (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i positions (0 : Int)) - (Znth i heights (0 : Int)))) ”
) ∨
(
forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (positions)) = n)) (PreH6 : (((@Zlength Int) (heights)) = n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH8 : (Pre trees)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH10 : (1 <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (2 <= answer)) (PreH13 : (answer <= (i + 1))) (PreH14 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full h n heights)
  ** (int64Array.full x n positions)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "occupied" ) )) # Int64 |-> (occupied))
|--
  “ (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i positions (0 : Int)) - (Znth i heights (0 : Int)))) ”
)

noncomputable def solver_safety_wit_7_split_goal_1 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (positions)) = n)) (PreH6 : (((@Zlength Int) (heights)) = n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH8 : (Pre trees)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH10 : (1 <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (2 <= answer)) (PreH13 : (answer <= (i + 1))) (PreH14 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full h n heights)
  ** (int64Array.full x n positions)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "occupied" ) )) # Int64 |-> (occupied))
|--
  “ (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_7_split_goal_2 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (positions)) = n)) (PreH6 : (((@Zlength Int) (heights)) = n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH8 : (Pre trees)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH10 : (1 <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (2 <= answer)) (PreH13 : (answer <= (i + 1))) (PreH14 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full h n heights)
  ** (int64Array.full x n positions)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "occupied" ) )) # Int64 |-> (occupied))
|--
  “ ((-9223372036854775808) <= ((Znth i positions (0 : Int)) - (Znth i heights (0 : Int)))) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) > occupied)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (positions)) = n)) (PreH7 : (((@Zlength Int) (heights)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH9 : (Pre trees)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1))) (PreH15 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full h n heights)
  ** (int64Array.full x n positions)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "occupied" ) )) # Int64 |-> (occupied))
|--
  “ ((answer + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (answer + 1)) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) > occupied)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (positions)) = n)) (PreH7 : (((@Zlength Int) (heights)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH9 : (Pre trees)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1))) (PreH15 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full h n heights)
  ** (int64Array.full x n positions)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "occupied" ) )) # Int64 |-> (occupied))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (positions)) = n)) (PreH7 : (((@Zlength Int) (heights)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH9 : (Pre trees)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1))) (PreH15 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full h n heights)
  ** (int64Array.full x n positions)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "occupied" ) )) # Int64 |-> (occupied))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_11 : Prop :=
  (
forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (positions)) = n)) (PreH7 : (((@Zlength Int) (heights)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH9 : (Pre trees)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1))) (PreH15 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full h n heights)
  ** (int64Array.full x n positions)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "occupied" ) )) # Int64 |-> (occupied))
|--
  “ (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i positions (0 : Int)) + (Znth i heights (0 : Int)))) ”
) ∨
(
forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (positions)) = n)) (PreH7 : (((@Zlength Int) (heights)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH9 : (Pre trees)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1))) (PreH15 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full h n heights)
  ** (int64Array.full x n positions)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "occupied" ) )) # Int64 |-> (occupied))
|--
  “ (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i positions (0 : Int)) + (Znth i heights (0 : Int)))) ”
)

noncomputable def solver_safety_wit_11_split_goal_1 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (positions)) = n)) (PreH7 : (((@Zlength Int) (heights)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH9 : (Pre trees)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1))) (PreH15 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full h n heights)
  ** (int64Array.full x n positions)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "occupied" ) )) # Int64 |-> (occupied))
|--
  “ (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_11_split_goal_2 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (positions)) = n)) (PreH7 : (((@Zlength Int) (heights)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH9 : (Pre trees)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1))) (PreH15 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full h n heights)
  ** (int64Array.full x n positions)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "occupied" ) )) # Int64 |-> (occupied))
|--
  “ ((-9223372036854775808) <= ((Znth i positions (0 : Int)) + (Znth i heights (0 : Int)))) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (positions)) = n)) (PreH7 : (((@Zlength Int) (heights)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH9 : (Pre trees)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1))) (PreH15 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full h n heights)
  ** (int64Array.full x n positions)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "occupied" ) )) # Int64 |-> (occupied))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) < (Znth (i + 1) positions (0 : Int)))) (PreH2 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH10 : (Pre trees)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1))) (PreH16 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full x n positions)
  ** (int64Array.full h n heights)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "occupied" ) )) # Int64 |-> (occupied))
|--
  “ ((answer + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (answer + 1)) ”

noncomputable def solver_safety_wit_14 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) < (Znth (i + 1) positions (0 : Int)))) (PreH2 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH10 : (Pre trees)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1))) (PreH16 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full x n positions)
  ** (int64Array.full h n heights)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "occupied" ) )) # Int64 |-> (occupied))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 : Prop :=
  (
forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) < (Znth (i + 1) positions (0 : Int)))) (PreH2 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH10 : (Pre trees)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1))) (PreH16 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full h n heights)
  ** (int64Array.full x n positions)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((answer + 1)))
  ** ((( &( "occupied" ) )) # Int64 |-> (occupied))
|--
  “ (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i positions (0 : Int)) + (Znth i heights (0 : Int)))) ”
) ∨
(
forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) < (Znth (i + 1) positions (0 : Int)))) (PreH2 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH10 : (Pre trees)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1))) (PreH16 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full h n heights)
  ** (int64Array.full x n positions)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((answer + 1)))
  ** ((( &( "occupied" ) )) # Int64 |-> (occupied))
|--
  “ (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i positions (0 : Int)) + (Znth i heights (0 : Int)))) ”
)

noncomputable def solver_safety_wit_15_split_goal_1 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) < (Znth (i + 1) positions (0 : Int)))) (PreH2 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH10 : (Pre trees)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1))) (PreH16 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full h n heights)
  ** (int64Array.full x n positions)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((answer + 1)))
  ** ((( &( "occupied" ) )) # Int64 |-> (occupied))
|--
  “ (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_15_split_goal_2 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) < (Znth (i + 1) positions (0 : Int)))) (PreH2 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH10 : (Pre trees)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1))) (PreH16 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full h n heights)
  ** (int64Array.full x n positions)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((answer + 1)))
  ** ((( &( "occupied" ) )) # Int64 |-> (occupied))
|--
  “ ((-9223372036854775808) <= ((Znth i positions (0 : Int)) + (Znth i heights (0 : Int)))) ”

noncomputable def solver_safety_wit_16 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) > occupied)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (positions)) = n)) (PreH7 : (((@Zlength Int) (heights)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH9 : (Pre trees)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1))) (PreH15 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full x n positions)
  ** (int64Array.full h n heights)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((answer + 1)))
  ** ((( &( "occupied" ) )) # Int64 |-> ((Znth i positions (0 : Int))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_17 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) > occupied)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (positions)) = n)) (PreH7 : (((@Zlength Int) (heights)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH9 : (Pre trees)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1))) (PreH15 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full x n positions)
  ** (int64Array.full h n heights)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((answer + 1)))
  ** ((( &( "occupied" ) )) # Int64 |-> ((Znth i positions (0 : Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) < (Znth (i + 1) positions (0 : Int)))) (PreH2 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH10 : (Pre trees)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1))) (PreH16 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full h n heights)
  ** (int64Array.full x n positions)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((answer + 1)))
  ** ((( &( "occupied" ) )) # Int64 |-> (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int)))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_19 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) < (Znth (i + 1) positions (0 : Int)))) (PreH2 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH10 : (Pre trees)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1))) (PreH16 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full h n heights)
  ** (int64Array.full x n positions)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((answer + 1)))
  ** ((( &( "occupied" ) )) # Int64 |-> (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) >= (Znth (i + 1) positions (0 : Int)))) (PreH2 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH10 : (Pre trees)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1))) (PreH16 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full x n positions)
  ** (int64Array.full h n heights)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "occupied" ) )) # Int64 |-> ((Znth i positions (0 : Int))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_21 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) >= (Znth (i + 1) positions (0 : Int)))) (PreH2 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH10 : (Pre trees)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1))) (PreH16 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full x n positions)
  ** (int64Array.full h n heights)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "h" ) )) # Ptr |-> (h))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** ((( &( "occupied" ) )) # Int64 |-> ((Znth i positions (0 : Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (n > 2)) (PreH2 : (1 <= ((@Zlength (Int × Int)) (trees)))) (PreH3 : (((@Zlength (Int × Int)) (trees)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (trees)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth i trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth i trees __default))) <= 1000000000))))) (PreH5 : (Pre trees)) (PreH6 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((@Prod.fst Int Int) ((Znth i trees __default))) = (Znth i positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i trees __default))) = (Znth i heights (0 : Int)))))) ,
  (int64Array.full x n positions)
  ** (int64Array.full h n heights)
|--
  “ (n = ((@Zlength (Int × Int)) (trees))) ” &&
  “ (3 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (positions)) = n) ” &&
  “ (((@Zlength Int) (heights)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000)))) ” &&
  “ (Pre trees) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int))))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n - 1)) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= (1 + 1)) ” &&
  “ (PrefixFellingState trees 1 (Znth (0 : Int) positions (0 : Int)) 2) ”
  &&  (int64Array.full x n positions)
  ** (int64Array.full h n heights)
) ∨
(
forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (n : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (n > 2)) (PreH2 : (1 <= ((@Zlength (Int × Int)) (trees)))) (PreH3 : (((@Zlength (Int × Int)) (trees)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (trees)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth i trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth i trees __default))) <= 1000000000))))) (PreH5 : (Pre trees)) (PreH6 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((@Prod.fst Int Int) ((Znth i trees __default))) = (Znth i positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i trees __default))) = (Znth i heights (0 : Int)))))) ,
  TT && emp 
|--
  “ (PrefixFellingState trees 1 (Znth (0 : Int) positions (0 : Int)) 2) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (n : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (n > 2)) (PreH2 : (1 <= ((@Zlength (Int × Int)) (trees)))) (PreH3 : (((@Zlength (Int × Int)) (trees)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (trees)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth i trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth i trees __default))) <= 1000000000))))) (PreH5 : (Pre trees)) (PreH6 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((@Prod.fst Int Int) ((Znth i trees __default))) = (Znth i positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i trees __default))) = (Znth i heights (0 : Int)))))) ,
  (PrefixFellingState trees 1 (Znth (0 : Int) positions (0 : Int)) 2)

noncomputable def solver_entail_wit_2_1 : Prop :=
  (
forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) > occupied)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (positions)) = n)) (PreH7 : (((@Zlength Int) (heights)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH9 : (Pre trees)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1))) (PreH15 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full x n positions)
  ** (int64Array.full h n heights)
|--
  “ (n = ((@Zlength (Int × Int)) (trees))) ” &&
  “ (3 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (positions)) = n) ” &&
  “ (((@Zlength Int) (heights)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000)))) ” &&
  “ (Pre trees) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int))))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ (2 <= (answer + 1)) ” &&
  “ ((answer + 1) <= ((i + 1) + 1)) ” &&
  “ (PrefixFellingState trees (i + 1) (Znth i positions (0 : Int)) (answer + 1)) ”
  &&  (int64Array.full x n positions)
  ** (int64Array.full h n heights)
) ∨
(
forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) > occupied)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (positions)) = n)) (PreH7 : (((@Zlength Int) (heights)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH9 : (Pre trees)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1))) (PreH15 : (PrefixFellingState trees i occupied answer)) ,
  TT && emp 
|--
  “ (PrefixFellingState trees (i + 1) (Znth i positions (0 : Int)) (answer + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) > occupied)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (positions)) = n)) (PreH7 : (((@Zlength Int) (heights)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH9 : (Pre trees)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1))) (PreH15 : (PrefixFellingState trees i occupied answer)) ,
  (PrefixFellingState trees (i + 1) (Znth i positions (0 : Int)) (answer + 1))

noncomputable def solver_entail_wit_2_2 : Prop :=
  (
forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) < (Znth (i + 1) positions (0 : Int)))) (PreH2 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH10 : (Pre trees)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1))) (PreH16 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full h n heights)
  ** (int64Array.full x n positions)
|--
  “ (n = ((@Zlength (Int × Int)) (trees))) ” &&
  “ (3 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (positions)) = n) ” &&
  “ (((@Zlength Int) (heights)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000)))) ” &&
  “ (Pre trees) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int))))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ (2 <= (answer + 1)) ” &&
  “ ((answer + 1) <= ((i + 1) + 1)) ” &&
  “ (PrefixFellingState trees (i + 1) ((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) (answer + 1)) ”
  &&  (int64Array.full x n positions)
  ** (int64Array.full h n heights)
) ∨
(
forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) < (Znth (i + 1) positions (0 : Int)))) (PreH2 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH10 : (Pre trees)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1))) (PreH16 : (PrefixFellingState trees i occupied answer)) ,
  TT && emp 
|--
  “ (PrefixFellingState trees (i + 1) ((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) (answer + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) < (Znth (i + 1) positions (0 : Int)))) (PreH2 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH10 : (Pre trees)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1))) (PreH16 : (PrefixFellingState trees i occupied answer)) ,
  (PrefixFellingState trees (i + 1) ((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) (answer + 1))

noncomputable def solver_entail_wit_2_3 : Prop :=
  (
forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) >= (Znth (i + 1) positions (0 : Int)))) (PreH2 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH10 : (Pre trees)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1))) (PreH16 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full x n positions)
  ** (int64Array.full h n heights)
|--
  “ (n = ((@Zlength (Int × Int)) (trees))) ” &&
  “ (3 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (positions)) = n) ” &&
  “ (((@Zlength Int) (heights)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000)))) ” &&
  “ (Pre trees) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int))))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ (2 <= answer) ” &&
  “ (answer <= ((i + 1) + 1)) ” &&
  “ (PrefixFellingState trees (i + 1) (Znth i positions (0 : Int)) answer) ”
  &&  (int64Array.full x n positions)
  ** (int64Array.full h n heights)
) ∨
(
forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) >= (Znth (i + 1) positions (0 : Int)))) (PreH2 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH10 : (Pre trees)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1))) (PreH16 : (PrefixFellingState trees i occupied answer)) ,
  TT && emp 
|--
  “ (PrefixFellingState trees (i + 1) (Znth i positions (0 : Int)) answer) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_3_split_goal_1 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) >= (Znth (i + 1) positions (0 : Int)))) (PreH2 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH10 : (Pre trees)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1))) (PreH16 : (PrefixFellingState trees i occupied answer)) ,
  (PrefixFellingState trees (i + 1) (Znth i positions (0 : Int)) answer)

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (positions)) = n)) (PreH6 : (((@Zlength Int) (heights)) = n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH8 : (Pre trees)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH10 : (1 <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (2 <= answer)) (PreH13 : (answer <= (i + 1))) (PreH14 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full x n positions)
  ** (int64Array.full h n heights)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib.Spec  trees answer) ”
  &&  (int64Array.full x n positions)
  ** (int64Array.full h n heights)
) ∨
(
forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (positions)) = n)) (PreH6 : (((@Zlength Int) (heights)) = n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH8 : (Pre trees)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH10 : (1 <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (2 <= answer)) (PreH13 : (answer <= (i + 1))) (PreH14 : (PrefixFellingState trees i occupied answer)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib.Spec  trees answer) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (positions)) = n)) (PreH6 : (((@Zlength Int) (heights)) = n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH8 : (Pre trees)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH10 : (1 <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (2 <= answer)) (PreH13 : (answer <= (i + 1))) (PreH14 : (PrefixFellingState trees i occupied answer)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib.Spec  trees answer)

noncomputable def solver_return_wit_2 : Prop :=
  (
forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (n <= 2)) (PreH2 : (1 <= ((@Zlength (Int × Int)) (trees)))) (PreH3 : (((@Zlength (Int × Int)) (trees)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (trees)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth i trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth i trees __default))) <= 1000000000))))) (PreH5 : (Pre trees)) (PreH6 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((@Prod.fst Int Int) ((Znth i trees __default))) = (Znth i positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i trees __default))) = (Znth i heights (0 : Int)))))) ,
  (int64Array.full x n positions)
  ** (int64Array.full h n heights)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib.Spec  trees n) ”
  &&  (int64Array.full x n positions)
  ** (int64Array.full h n heights)
) ∨
(
forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (n : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (n <= 2)) (PreH2 : (1 <= ((@Zlength (Int × Int)) (trees)))) (PreH3 : (((@Zlength (Int × Int)) (trees)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (trees)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth i trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth i trees __default))) <= 1000000000))))) (PreH5 : (Pre trees)) (PreH6 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((@Prod.fst Int Int) ((Znth i trees __default))) = (Znth i positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i trees __default))) = (Znth i heights (0 : Int)))))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib.Spec  trees n) ”
  &&  emp
)

noncomputable def solver_return_wit_2_split_goal_1 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (n : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (n <= 2)) (PreH2 : (1 <= ((@Zlength (Int × Int)) (trees)))) (PreH3 : (((@Zlength (Int × Int)) (trees)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (trees)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth i trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth i trees __default))) <= 1000000000))))) (PreH5 : (Pre trees)) (PreH6 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((@Prod.fst Int Int) ((Znth i trees __default))) = (Znth i positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i trees __default))) = (Znth i heights (0 : Int)))))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib.Spec  trees n)

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (n > 2)) (PreH2 : (1 <= ((@Zlength (Int × Int)) (trees)))) (PreH3 : (((@Zlength (Int × Int)) (trees)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (trees)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth i trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth i trees __default))) <= 1000000000))))) (PreH5 : (Pre trees)) (PreH6 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((@Prod.fst Int Int) ((Znth i trees __default))) = (Znth i positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i trees __default))) = (Znth i heights (0 : Int)))))) ,
  (int64Array.full x n positions)
  ** (int64Array.full h n heights)
|--
  “ (n > 2) ” &&
  “ (1 <= ((@Zlength (Int × Int)) (trees))) ” &&
  “ (((@Zlength (Int × Int)) (trees)) <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (trees)))) -> (((1 <= ((@Prod.fst Int Int) ((Znth i trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth i trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth i trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth i trees __default))) <= 1000000000)))) ” &&
  “ (Pre trees) ” &&
  “ (n = ((@Zlength (Int × Int)) (trees))) ” &&
  “ (((@Zlength Int) (positions)) = n) ” &&
  “ (((@Zlength Int) (heights)) = n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((((@Prod.fst Int Int) ((Znth i trees __default))) = (Znth i positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth i trees __default))) = (Znth i heights (0 : Int))))) ”
  &&  (((x + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) positions (0 : Int))))
  ** (int64Array.missing_i x (0 : Int) (0 : Int) n positions)
  ** (int64Array.full h n heights)

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (positions)) = n)) (PreH6 : (((@Zlength Int) (heights)) = n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH8 : (Pre trees)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH10 : (1 <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (2 <= answer)) (PreH13 : (answer <= (i + 1))) (PreH14 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full x n positions)
  ** (int64Array.full h n heights)
|--
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength (Int × Int)) (trees))) ” &&
  “ (3 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (positions)) = n) ” &&
  “ (((@Zlength Int) (heights)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000)))) ” &&
  “ (Pre trees) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int))))) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (2 <= answer) ” &&
  “ (answer <= (i + 1)) ” &&
  “ (PrefixFellingState trees i occupied answer) ”
  &&  (((x + (i * sizeof(INT64)))) # Int64 |-> ((Znth i positions (0 : Int))))
  ** (int64Array.missing_i x i (0 : Int) n positions)
  ** (int64Array.full h n heights)

noncomputable def solver_partial_solve_wit_3 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH3 : (3 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (positions)) = n)) (PreH6 : (((@Zlength Int) (heights)) = n)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH8 : (Pre trees)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH10 : (1 <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (2 <= answer)) (PreH13 : (answer <= (i + 1))) (PreH14 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full x n positions)
  ** (int64Array.full h n heights)
|--
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength (Int × Int)) (trees))) ” &&
  “ (3 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (positions)) = n) ” &&
  “ (((@Zlength Int) (heights)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000)))) ” &&
  “ (Pre trees) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int))))) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (2 <= answer) ” &&
  “ (answer <= (i + 1)) ” &&
  “ (PrefixFellingState trees i occupied answer) ”
  &&  (((h + (i * sizeof(INT64)))) # Int64 |-> ((Znth i heights (0 : Int))))
  ** (int64Array.missing_i h i (0 : Int) n heights)
  ** (int64Array.full x n positions)

noncomputable def solver_partial_solve_wit_4 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) > occupied)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (positions)) = n)) (PreH7 : (((@Zlength Int) (heights)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH9 : (Pre trees)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1))) (PreH15 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full h n heights)
  ** (int64Array.full x n positions)
|--
  “ (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) > occupied) ” &&
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength (Int × Int)) (trees))) ” &&
  “ (3 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (positions)) = n) ” &&
  “ (((@Zlength Int) (heights)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000)))) ” &&
  “ (Pre trees) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int))))) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (2 <= answer) ” &&
  “ (answer <= (i + 1)) ” &&
  “ (PrefixFellingState trees i occupied answer) ”
  &&  (((x + (i * sizeof(INT64)))) # Int64 |-> ((Znth i positions (0 : Int))))
  ** (int64Array.missing_i x i (0 : Int) n positions)
  ** (int64Array.full h n heights)

noncomputable def solver_partial_solve_wit_5 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (positions)) = n)) (PreH7 : (((@Zlength Int) (heights)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH9 : (Pre trees)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1))) (PreH15 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full h n heights)
  ** (int64Array.full x n positions)
|--
  “ (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied) ” &&
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength (Int × Int)) (trees))) ” &&
  “ (3 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (positions)) = n) ” &&
  “ (((@Zlength Int) (heights)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000)))) ” &&
  “ (Pre trees) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int))))) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (2 <= answer) ” &&
  “ (answer <= (i + 1)) ” &&
  “ (PrefixFellingState trees i occupied answer) ”
  &&  (((x + (i * sizeof(INT64)))) # Int64 |-> ((Znth i positions (0 : Int))))
  ** (int64Array.missing_i x i (0 : Int) n positions)
  ** (int64Array.full h n heights)

noncomputable def solver_partial_solve_wit_6 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (positions)) = n)) (PreH7 : (((@Zlength Int) (heights)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH9 : (Pre trees)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1))) (PreH15 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full x n positions)
  ** (int64Array.full h n heights)
|--
  “ (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied) ” &&
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength (Int × Int)) (trees))) ” &&
  “ (3 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (positions)) = n) ” &&
  “ (((@Zlength Int) (heights)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000)))) ” &&
  “ (Pre trees) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int))))) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (2 <= answer) ” &&
  “ (answer <= (i + 1)) ” &&
  “ (PrefixFellingState trees i occupied answer) ”
  &&  (((h + (i * sizeof(INT64)))) # Int64 |-> ((Znth i heights (0 : Int))))
  ** (int64Array.missing_i h i (0 : Int) n heights)
  ** (int64Array.full x n positions)

noncomputable def solver_partial_solve_wit_7 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH2 : ((i + 1) < n)) (PreH3 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH4 : (3 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (positions)) = n)) (PreH7 : (((@Zlength Int) (heights)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH9 : (Pre trees)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH11 : (1 <= i)) (PreH12 : (i <= (n - 1))) (PreH13 : (2 <= answer)) (PreH14 : (answer <= (i + 1))) (PreH15 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full h n heights)
  ** (int64Array.full x n positions)
|--
  “ (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied) ” &&
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength (Int × Int)) (trees))) ” &&
  “ (3 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (positions)) = n) ” &&
  “ (((@Zlength Int) (heights)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000)))) ” &&
  “ (Pre trees) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int))))) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (2 <= answer) ” &&
  “ (answer <= (i + 1)) ” &&
  “ (PrefixFellingState trees i occupied answer) ”
  &&  (((x + ((i + 1) * sizeof(INT64)))) # Int64 |-> ((Znth (i + 1) positions (0 : Int))))
  ** (int64Array.missing_i x (i + 1) (0 : Int) n positions)
  ** (int64Array.full h n heights)

noncomputable def solver_partial_solve_wit_8 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) < (Znth (i + 1) positions (0 : Int)))) (PreH2 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH10 : (Pre trees)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1))) (PreH16 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full x n positions)
  ** (int64Array.full h n heights)
|--
  “ (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) < (Znth (i + 1) positions (0 : Int))) ” &&
  “ (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied) ” &&
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength (Int × Int)) (trees))) ” &&
  “ (3 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (positions)) = n) ” &&
  “ (((@Zlength Int) (heights)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000)))) ” &&
  “ (Pre trees) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int))))) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (2 <= answer) ” &&
  “ (answer <= (i + 1)) ” &&
  “ (PrefixFellingState trees i occupied answer) ”
  &&  (((x + (i * sizeof(INT64)))) # Int64 |-> ((Znth i positions (0 : Int))))
  ** (int64Array.missing_i x i (0 : Int) n positions)
  ** (int64Array.full h n heights)

noncomputable def solver_partial_solve_wit_9 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) < (Znth (i + 1) positions (0 : Int)))) (PreH2 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH10 : (Pre trees)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1))) (PreH16 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full x n positions)
  ** (int64Array.full h n heights)
|--
  “ (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) < (Znth (i + 1) positions (0 : Int))) ” &&
  “ (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied) ” &&
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength (Int × Int)) (trees))) ” &&
  “ (3 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (positions)) = n) ” &&
  “ (((@Zlength Int) (heights)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000)))) ” &&
  “ (Pre trees) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int))))) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (2 <= answer) ” &&
  “ (answer <= (i + 1)) ” &&
  “ (PrefixFellingState trees i occupied answer) ”
  &&  (((h + (i * sizeof(INT64)))) # Int64 |-> ((Znth i heights (0 : Int))))
  ** (int64Array.missing_i h i (0 : Int) n heights)
  ** (int64Array.full x n positions)

noncomputable def solver_partial_solve_wit_10 : Prop :=
  forall (trees : (List (Int × Int))) (positions : (List Int)) (heights : (List Int)) (x : Int) (h : Int) (n : Int) (i : Int) (answer : Int) (occupied : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) >= (Znth (i + 1) positions (0 : Int)))) (PreH2 : (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied)) (PreH3 : ((i + 1) < n)) (PreH4 : (n = ((@Zlength (Int × Int)) (trees)))) (PreH5 : (3 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (positions)) = n)) (PreH8 : (((@Zlength Int) (heights)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000))))) (PreH10 : (Pre trees)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int)))))) (PreH12 : (1 <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (2 <= answer)) (PreH15 : (answer <= (i + 1))) (PreH16 : (PrefixFellingState trees i occupied answer)) ,
  (int64Array.full x n positions)
  ** (int64Array.full h n heights)
|--
  “ (((Znth i positions (0 : Int)) + (Znth i heights (0 : Int))) >= (Znth (i + 1) positions (0 : Int))) ” &&
  “ (((Znth i positions (0 : Int)) - (Znth i heights (0 : Int))) <= occupied) ” &&
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength (Int × Int)) (trees))) ” &&
  “ (3 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (positions)) = n) ” &&
  “ (((@Zlength Int) (heights)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((1 <= ((@Prod.fst Int Int) ((Znth j trees __default)))) ∧ (((@Prod.fst Int Int) ((Znth j trees __default))) <= 1000000000)) ∧ ((1 <= ((@Prod.snd Int Int) ((Znth j trees __default)))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) <= 1000000000)))) ” &&
  “ (Pre trees) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((((@Prod.fst Int Int) ((Znth j trees __default))) = (Znth j positions (0 : Int))) ∧ (((@Prod.snd Int Int) ((Znth j trees __default))) = (Znth j heights (0 : Int))))) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (2 <= answer) ” &&
  “ (answer <= (i + 1)) ” &&
  “ (PrefixFellingState trees i occupied answer) ”
  &&  (((x + (i * sizeof(INT64)))) # Int64 |-> ((Znth i positions (0 : Int))))
  ** (int64Array.missing_i x i (0 : Int) n positions)
  ** (int64Array.full h n heights)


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
  proof_of_solver_safety_wit_12 : solver_safety_wit_12
  proof_of_solver_safety_wit_13 : solver_safety_wit_13
  proof_of_solver_safety_wit_14 : solver_safety_wit_14
  proof_of_solver_safety_wit_16 : solver_safety_wit_16
  proof_of_solver_safety_wit_17 : solver_safety_wit_17
  proof_of_solver_safety_wit_18 : solver_safety_wit_18
  proof_of_solver_safety_wit_19 : solver_safety_wit_19
  proof_of_solver_safety_wit_20 : solver_safety_wit_20
  proof_of_solver_safety_wit_21 : solver_safety_wit_21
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
  proof_of_solver_safety_wit_7 : solver_safety_wit_7
  proof_of_solver_safety_wit_11 : solver_safety_wit_11
  proof_of_solver_safety_wit_15 : solver_safety_wit_15
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2
  proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3
  proof_of_solver_return_wit_1 : solver_return_wit_1
  proof_of_solver_return_wit_2 : solver_return_wit_2

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_goal
