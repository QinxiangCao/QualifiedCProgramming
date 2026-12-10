import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_lib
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
  forall (text : (List Int)) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> (((Znth i text (0 : Int)) = 48) ∨ ((Znth i text (0 : Int)) = 49)))) ,
  ((( &( "zeros" ) )) # Int |->_)
  ** ((( &( "seen_one" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (text : (List Int)) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> (((Znth i text (0 : Int)) = 48) ∨ ((Znth i text (0 : Int)) = 49)))) ,
  ((( &( "seen_one" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (text : (List Int)) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> (((Znth i text (0 : Int)) = 48) ∨ ((Znth i text (0 : Int)) = 49)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "zeros" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "seen_one" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (text : (List Int)) (s : Int) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100)) (PreH3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= seen_one)) (PreH7 : (seen_one <= 1)) (PreH8 : ((0 : Int) <= zeros)) (PreH9 : (zeros <= i)) (PreH10 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH11 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "seen_one" ) )) # Int |-> (seen_one))
  ** ((( &( "zeros" ) )) # Int |-> (zeros))
|--
  “ (49 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 49) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (text : (List Int)) (s : Int) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "seen_one" ) )) # Int |-> (seen_one))
  ** ((( &( "zeros" ) )) # Int |-> (zeros))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (text : (List Int)) (s : Int) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH13 : (seen_one ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "seen_one" ) )) # Int |-> (seen_one))
  ** ((( &( "zeros" ) )) # Int |-> (zeros))
|--
  “ ((zeros + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (zeros + 1)) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (text : (List Int)) (s : Int) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH13 : (seen_one ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "seen_one" ) )) # Int |-> (seen_one))
  ** ((( &( "zeros" ) )) # Int |-> (zeros))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (text : (List Int)) (s : Int) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "seen_one" ) )) # Int |-> (1))
  ** ((( &( "zeros" ) )) # Int |-> (zeros))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (text : (List Int)) (s : Int) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "seen_one" ) )) # Int |-> (1))
  ** ((( &( "zeros" ) )) # Int |-> (zeros))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (text : (List Int)) (s : Int) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH13 : (seen_one ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "seen_one" ) )) # Int |-> (seen_one))
  ** ((( &( "zeros" ) )) # Int |-> ((zeros + 1)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (text : (List Int)) (s : Int) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH13 : (seen_one ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "seen_one" ) )) # Int |-> (seen_one))
  ** ((( &( "zeros" ) )) # Int |-> ((zeros + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (text : (List Int)) (s : Int) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH13 : (seen_one = (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "seen_one" ) )) # Int |-> (seen_one))
  ** ((( &( "zeros" ) )) # Int |-> (zeros))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (text : (List Int)) (s : Int) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH13 : (seen_one = (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "seen_one" ) )) # Int |-> (seen_one))
  ** ((( &( "zeros" ) )) # Int |-> (zeros))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 : Prop :=
  forall (text : (List Int)) (s : Int) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100)) (PreH3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= seen_one)) (PreH7 : (seen_one <= 1)) (PreH8 : ((0 : Int) <= zeros)) (PreH9 : (zeros <= i)) (PreH10 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH11 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "seen_one" ) )) # Int |-> (seen_one))
  ** ((( &( "zeros" ) )) # Int |-> (zeros))
|--
  “ (6 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 6) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (text : (List Int)) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> (((Znth i text (0 : Int)) = 48) ∨ ((Znth i text (0 : Int)) = 49)))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (PrefixScan ((@sublist Int) ((0 : Int)) ((0 : Int)) (text)) (0 : Int) (0 : Int)) ”
  &&  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> (((Znth i text (0 : Int)) = 48) ∨ ((Znth i text (0 : Int)) = 49)))) ,
  TT && emp 
|--
  “ (PrefixScan ((@sublist Int) ((0 : Int)) ((0 : Int)) (text)) (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (text : (List Int)) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> (((Znth i text (0 : Int)) = 48) ∨ ((Znth i text (0 : Int)) = 49)))) ,
  (PrefixScan ((@sublist Int) ((0 : Int)) ((0 : Int)) (text)) (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_2_1 : Prop :=
  (
forall (text : (List Int)) (s : Int) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ ((0 : Int) <= zeros) ” &&
  “ (zeros <= (i + 1)) ” &&
  “ (PrefixScan ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) 1 zeros) ”
  &&  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (PrefixScan ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) 1 zeros) ” &&
  “ ((i + 1) <= ((@Zlength Int) (text))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 : Prop :=
  forall (text : (List Int)) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (PrefixScan ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) 1 zeros)

noncomputable def solver_entail_wit_2_1_split_goal_2 : Prop :=
  forall (text : (List Int)) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  ((i + 1) <= ((@Zlength Int) (text)))

noncomputable def solver_entail_wit_2_2 : Prop :=
  (
forall (text : (List Int)) (s : Int) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH13 : (seen_one ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= seen_one) ” &&
  “ (seen_one <= 1) ” &&
  “ ((0 : Int) <= (zeros + 1)) ” &&
  “ ((zeros + 1) <= (i + 1)) ” &&
  “ (PrefixScan ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) seen_one (zeros + 1)) ”
  &&  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH13 : (seen_one ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (PrefixScan ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) seen_one (zeros + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (text))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 : Prop :=
  forall (text : (List Int)) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH13 : (seen_one ≠ (0 : Int))) ,
  (PrefixScan ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) seen_one (zeros + 1))

noncomputable def solver_entail_wit_2_2_split_goal_2 : Prop :=
  forall (text : (List Int)) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH13 : (seen_one ≠ (0 : Int))) ,
  ((i + 1) <= ((@Zlength Int) (text)))

noncomputable def solver_entail_wit_2_3 : Prop :=
  (
forall (text : (List Int)) (s : Int) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH13 : (seen_one = (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= seen_one) ” &&
  “ (seen_one <= 1) ” &&
  “ ((0 : Int) <= zeros) ” &&
  “ (zeros <= (i + 1)) ” &&
  “ (PrefixScan ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) seen_one zeros) ”
  &&  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH13 : (seen_one = (0 : Int))) ,
  TT && emp 
|--
  “ (PrefixScan ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) (0 : Int) zeros) ” &&
  “ ((i + 1) <= ((@Zlength Int) (text))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_3_split_goal_1 : Prop :=
  forall (text : (List Int)) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH13 : (seen_one = (0 : Int))) ,
  (PrefixScan ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) (0 : Int) zeros)

noncomputable def solver_entail_wit_2_3_split_goal_2 : Prop :=
  forall (text : (List Int)) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH13 : (seen_one = (0 : Int))) ,
  ((i + 1) <= ((@Zlength Int) (text)))

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (text : (List Int)) (s : Int) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : (zeros < 6)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_lib.Spec  text (0 : Int)) ”
  &&  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : (zeros < 6)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_lib.Spec  text (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 : Prop :=
  forall (text : (List Int)) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : (zeros < 6)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_lib.Spec  text (0 : Int))

noncomputable def solver_return_wit_2 : Prop :=
  (
forall (text : (List Int)) (s : Int) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : (zeros >= 6)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_lib.Spec  text 1) ”
  &&  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : (zeros >= 6)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_lib.Spec  text 1) ”
  &&  emp
)

noncomputable def solver_return_wit_2_split_goal_1 : Prop :=
  forall (text : (List Int)) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : (zeros >= 6)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_lib.Spec  text 1)

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (text : (List Int)) (s : Int) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100)) (PreH3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= seen_one)) (PreH7 : (seen_one <= 1)) (PreH8 : ((0 : Int) <= zeros)) (PreH9 : (zeros <= i)) (PreH10 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= seen_one) ” &&
  “ (seen_one <= 1) ” &&
  “ ((0 : Int) <= zeros) ” &&
  “ (zeros <= i) ” &&
  “ (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (text : (List Int)) (s : Int) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100)) (PreH3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= seen_one)) (PreH7 : (seen_one <= 1)) (PreH8 : ((0 : Int) <= zeros)) (PreH9 : (zeros <= i)) (PreH10 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH11 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= seen_one) ” &&
  “ (seen_one <= 1) ” &&
  “ ((0 : Int) <= zeros) ” &&
  “ (zeros <= i) ” &&
  “ (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros) ” &&
  “ ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))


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
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2
  proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3
  proof_of_solver_return_wit_1 : solver_return_wit_1
  proof_of_solver_return_wit_2 : solver_return_wit_2

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_goal
