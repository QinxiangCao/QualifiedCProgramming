import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_lib

import SimpleC.stdlib.string_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_lib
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

noncomputable def solver_safety_wit_1_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (lights)))) (PreH2 : (1 <= ((@Zlength Int) (lights)))) (PreH3 : (((@Zlength Int) (lights)) <= 200000)) (PreH4 : (c = 114)) (PreH5 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH6 : (Pre c lights)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (103 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 103) ”

noncomputable def solver_safety_wit_2_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (lights)))) (PreH2 : (1 <= ((@Zlength Int) (lights)))) (PreH3 : (((@Zlength Int) (lights)) <= 200000)) (PreH4 : (c = 121)) (PreH5 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH6 : (Pre c lights)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (103 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 103) ”

noncomputable def solver_safety_wit_3_green : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (lights)))) (PreH2 : (1 <= ((@Zlength Int) (lights)))) (PreH3 : (((@Zlength Int) (lights)) <= 200000)) (PreH4 : (c = 103)) (PreH5 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH6 : (Pre c lights)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (103 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 103) ”

noncomputable def solver_safety_wit_4_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c = 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ False ”

noncomputable def solver_safety_wit_5_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c = 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ False ”

noncomputable def solver_safety_wit_6_green : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 103)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ False ”

noncomputable def solver_safety_wit_7_green : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c = 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 103)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_8_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "next_green" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_9_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "next_green" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "next_green" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_11_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "next_green" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_13_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_14_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "next_green" ) )) # Int |-> ((-1)))
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (((2 * n) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * n) - 1)) ”

noncomputable def solver_safety_wit_15_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "next_green" ) )) # Int |-> ((-1)))
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((2 * n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * n)) ”

noncomputable def solver_safety_wit_16_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "next_green" ) )) # Int |-> ((-1)))
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_17_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "next_green" ) )) # Int |-> ((-1)))
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "next_green" ) )) # Int |-> ((-1)))
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (((2 * n) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * n) - 1)) ”

noncomputable def solver_safety_wit_19_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "next_green" ) )) # Int |-> ((-1)))
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((2 * n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * n)) ”

noncomputable def solver_safety_wit_20_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "next_green" ) )) # Int |-> ((-1)))
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_21_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "next_green" ) )) # Int |-> ((-1)))
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (n_2 = ((@Zlength Int) (lights)))) (PreH2 : (1 <= n_2)) (PreH3 : (n_2 <= 200000)) (PreH4 : (c_2 = 114)) (PreH5 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH6 : (Pre c_2 lights)) (PreH7 : ((-1) <= i)) (PreH8 : (i < (2 * n_2))) (PreH9 : ((0 : Int) <= ans)) (PreH10 : (ans <= n_2)) (PreH11 : ((-1) <= next_green)) (PreH12 : (next_green < (2 * n_2))) (PreH13 : (TrafficScanState c_2 lights i ans next_green)) (PreH14 : (c ≠ 103)) (PreH15 : (n = ((@Zlength Int) (lights)))) (PreH16 : (1 <= ((@Zlength Int) (lights)))) (PreH17 : (((@Zlength Int) (lights)) <= 200000)) (PreH18 : (c = 114)) (PreH19 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH20 : (Pre c lights)) ,
  ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_23_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (n_2 = ((@Zlength Int) (lights)))) (PreH2 : (1 <= n_2)) (PreH3 : (n_2 <= 200000)) (PreH4 : (c_2 = 121)) (PreH5 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH6 : (Pre c_2 lights)) (PreH7 : ((-1) <= i)) (PreH8 : (i < (2 * n_2))) (PreH9 : ((0 : Int) <= ans)) (PreH10 : (ans <= n_2)) (PreH11 : ((-1) <= next_green)) (PreH12 : (next_green < (2 * n_2))) (PreH13 : (TrafficScanState c_2 lights i ans next_green)) (PreH14 : (c ≠ 103)) (PreH15 : (n = ((@Zlength Int) (lights)))) (PreH16 : (1 <= ((@Zlength Int) (lights)))) (PreH17 : (((@Zlength Int) (lights)) <= 200000)) (PreH18 : (c = 121)) (PreH19 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH20 : (Pre c lights)) ,
  ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_24_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.rem i n_2))) (PreH2 : ((Z.rem i n_2) < n_2)) (PreH3 : (next_green <= INT_MAX)) (PreH4 : (ans <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= (0 : Int))) (PreH8 : (n_2 = ((@Zlength Int) (lights)))) (PreH9 : (1 <= n_2)) (PreH10 : (n_2 <= 200000)) (PreH11 : (c_2 = 114)) (PreH12 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH13 : (Pre c_2 lights)) (PreH14 : ((-1) <= i)) (PreH15 : (i < (2 * n_2))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans <= n_2)) (PreH18 : ((-1) <= next_green)) (PreH19 : (next_green < (2 * n_2))) (PreH20 : (TrafficScanState c_2 lights i ans next_green)) (PreH21 : (c ≠ 103)) (PreH22 : (n = ((@Zlength Int) (lights)))) (PreH23 : (1 <= ((@Zlength Int) (lights)))) (PreH24 : (((@Zlength Int) (lights)) <= 200000)) (PreH25 : (c = 114)) (PreH26 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH27 : (Pre c lights)) ,
  ((( &( "ch" ) )) # Char |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i ≠ (INT_MIN)) ∨ (n_2 ≠ (-1))) ” &&
  “ (n_2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_25_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.rem i n_2))) (PreH2 : ((Z.rem i n_2) < n_2)) (PreH3 : (next_green <= INT_MAX)) (PreH4 : (ans <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= (0 : Int))) (PreH8 : (n_2 = ((@Zlength Int) (lights)))) (PreH9 : (1 <= n_2)) (PreH10 : (n_2 <= 200000)) (PreH11 : (c_2 = 121)) (PreH12 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH13 : (Pre c_2 lights)) (PreH14 : ((-1) <= i)) (PreH15 : (i < (2 * n_2))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans <= n_2)) (PreH18 : ((-1) <= next_green)) (PreH19 : (next_green < (2 * n_2))) (PreH20 : (TrafficScanState c_2 lights i ans next_green)) (PreH21 : (c ≠ 103)) (PreH22 : (n = ((@Zlength Int) (lights)))) (PreH23 : (1 <= ((@Zlength Int) (lights)))) (PreH24 : (((@Zlength Int) (lights)) <= 200000)) (PreH25 : (c = 121)) (PreH26 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH27 : (Pre c lights)) ,
  ((( &( "ch" ) )) # Char |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i ≠ (INT_MIN)) ∨ (n_2 ≠ (-1))) ” &&
  “ (n_2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_26_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.rem i n_2))) (PreH2 : ((Z.rem i n_2) < n_2)) (PreH3 : (next_green <= INT_MAX)) (PreH4 : (ans <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= (0 : Int))) (PreH8 : (n_2 = ((@Zlength Int) (lights)))) (PreH9 : (1 <= n_2)) (PreH10 : (n_2 <= 200000)) (PreH11 : (c_2 = 114)) (PreH12 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH13 : (Pre c_2 lights)) (PreH14 : ((-1) <= i)) (PreH15 : (i < (2 * n_2))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans <= n_2)) (PreH18 : ((-1) <= next_green)) (PreH19 : (next_green < (2 * n_2))) (PreH20 : (TrafficScanState c_2 lights i ans next_green)) (PreH21 : (c ≠ 103)) (PreH22 : (n = ((@Zlength Int) (lights)))) (PreH23 : (1 <= ((@Zlength Int) (lights)))) (PreH24 : (((@Zlength Int) (lights)) <= 200000)) (PreH25 : (c = 114)) (PreH26 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH27 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "ch" ) )) # Char |-> ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (103 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 103) ”

noncomputable def solver_safety_wit_27_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.rem i n_2))) (PreH2 : ((Z.rem i n_2) < n_2)) (PreH3 : (next_green <= INT_MAX)) (PreH4 : (ans <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= (0 : Int))) (PreH8 : (n_2 = ((@Zlength Int) (lights)))) (PreH9 : (1 <= n_2)) (PreH10 : (n_2 <= 200000)) (PreH11 : (c_2 = 121)) (PreH12 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH13 : (Pre c_2 lights)) (PreH14 : ((-1) <= i)) (PreH15 : (i < (2 * n_2))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans <= n_2)) (PreH18 : ((-1) <= next_green)) (PreH19 : (next_green < (2 * n_2))) (PreH20 : (TrafficScanState c_2 lights i ans next_green)) (PreH21 : (c ≠ 103)) (PreH22 : (n = ((@Zlength Int) (lights)))) (PreH23 : (1 <= ((@Zlength Int) (lights)))) (PreH24 : (((@Zlength Int) (lights)) <= 200000)) (PreH25 : (c = 121)) (PreH26 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH27 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "ch" ) )) # Char |-> ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (103 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 103) ”

noncomputable def solver_safety_wit_28_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "ch" ) )) # Char |-> ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ False ”

noncomputable def solver_safety_wit_29_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "ch" ) )) # Char |-> ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ False ”

noncomputable def solver_safety_wit_30_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "ch" ) )) # Char |-> ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((next_green - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (next_green - i)) ”

noncomputable def solver_safety_wit_31_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "ch" ) )) # Char |-> ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((next_green - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (next_green - i)) ”

noncomputable def solver_safety_wit_32_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "ch" ) )) # Char |-> ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((next_green - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (next_green - i)) ”

noncomputable def solver_safety_wit_33_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "ch" ) )) # Char |-> ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((next_green - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (next_green - i)) ”

noncomputable def solver_safety_wit_34_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> ((next_green - i)))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_35_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> ((next_green - i)))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_36_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> ((next_green - i)))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_37_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> ((next_green - i)))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_38_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_39_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_40_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_41_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_42_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_43_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_44_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_45_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_46_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_47_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_48_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_49_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_50_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_51_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_52_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_53_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_54_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) <= ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_55_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) <= ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_56_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) <= ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_57_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) <= ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1_red : Prop :=
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (c = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ” &&
  “ ((-1) <= ((2 * n) - 1)) ” &&
  “ (((2 * n) - 1) < (2 * n)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((-1) <= (-1)) ” &&
  “ ((-1) < (2 * n)) ” &&
  “ (TrafficScanState c lights ((2 * n) - 1) (0 : Int) (-1)) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 114 lights ((2 * n) - 1) (0 : Int) (-1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_red_split_goal_1 : Prop :=
  forall (lights : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  (TrafficScanState 114 lights ((2 * n) - 1) (0 : Int) (-1))

noncomputable def solver_entail_wit_2_yellow : Prop :=
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (c = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ” &&
  “ ((-1) <= ((2 * n) - 1)) ” &&
  “ (((2 * n) - 1) < (2 * n)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((-1) <= (-1)) ” &&
  “ ((-1) < (2 * n)) ” &&
  “ (TrafficScanState c lights ((2 * n) - 1) (0 : Int) (-1)) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 121 lights ((2 * n) - 1) (0 : Int) (-1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_yellow_split_goal_1 : Prop :=
  forall (lights : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  (TrafficScanState 121 lights ((2 * n) - 1) (0 : Int) (-1))

noncomputable def solver_entail_wit_3_red : Prop :=
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (n_2 = ((@Zlength Int) (lights)))) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= 200000)) (PreH5 : (c_2 = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c_2 lights)) (PreH8 : ((-1) <= i)) (PreH9 : (i < (2 * n_2))) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= n_2)) (PreH12 : ((-1) <= next_green)) (PreH13 : (next_green < (2 * n_2))) (PreH14 : (TrafficScanState c_2 lights i ans next_green)) (PreH15 : (c ≠ 103)) (PreH16 : (n = ((@Zlength Int) (lights)))) (PreH17 : (1 <= ((@Zlength Int) (lights)))) (PreH18 : (((@Zlength Int) (lights)) <= 200000)) (PreH19 : (c = 114)) (PreH20 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH21 : (Pre c lights)) ,
  ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((0 : Int) <= (Z.rem i n_2)) ” &&
  “ ((Z.rem i n_2) < n_2) ” &&
  “ (next_green <= INT_MAX) ” &&
  “ (ans <= INT_MAX) ” &&
  “ (next_green >= INT_MIN) ” &&
  “ (ans >= INT_MIN) ” &&
  “ (i >= (0 : Int)) ” &&
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= i) ” &&
  “ (i < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= next_green) ” &&
  “ (next_green < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights i ans next_green) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (next_green <= INT_MAX)) (PreH2 : (ans <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n_2 <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n_2 >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  TT && emp 
|--
  “ ((Z.rem i n_2) < n_2) ” &&
  “ ((0 : Int) <= (Z.rem i n_2)) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_red_split_goal_1 : Prop :=
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (next_green <= INT_MAX)) (PreH2 : (ans <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n_2 <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n_2 >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  ((Z.rem i n_2) < n_2)

noncomputable def solver_entail_wit_3_red_split_goal_2 : Prop :=
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (next_green <= INT_MAX)) (PreH2 : (ans <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n_2 <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n_2 >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  ((0 : Int) <= (Z.rem i n_2))

noncomputable def solver_entail_wit_4_yellow : Prop :=
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (n_2 = ((@Zlength Int) (lights)))) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= 200000)) (PreH5 : (c_2 = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c_2 lights)) (PreH8 : ((-1) <= i)) (PreH9 : (i < (2 * n_2))) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= n_2)) (PreH12 : ((-1) <= next_green)) (PreH13 : (next_green < (2 * n_2))) (PreH14 : (TrafficScanState c_2 lights i ans next_green)) (PreH15 : (c ≠ 103)) (PreH16 : (n = ((@Zlength Int) (lights)))) (PreH17 : (1 <= ((@Zlength Int) (lights)))) (PreH18 : (((@Zlength Int) (lights)) <= 200000)) (PreH19 : (c = 121)) (PreH20 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH21 : (Pre c lights)) ,
  ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((0 : Int) <= (Z.rem i n_2)) ” &&
  “ ((Z.rem i n_2) < n_2) ” &&
  “ (next_green <= INT_MAX) ” &&
  “ (ans <= INT_MAX) ” &&
  “ (next_green >= INT_MIN) ” &&
  “ (ans >= INT_MIN) ” &&
  “ (i >= (0 : Int)) ” &&
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= i) ” &&
  “ (i < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= next_green) ” &&
  “ (next_green < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights i ans next_green) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (next_green <= INT_MAX)) (PreH2 : (ans <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n_2 <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n_2 >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  TT && emp 
|--
  “ ((Z.rem i n_2) < n_2) ” &&
  “ ((0 : Int) <= (Z.rem i n_2)) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_yellow_split_goal_1 : Prop :=
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (next_green <= INT_MAX)) (PreH2 : (ans <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n_2 <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n_2 >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  ((Z.rem i n_2) < n_2)

noncomputable def solver_entail_wit_4_yellow_split_goal_2 : Prop :=
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (next_green <= INT_MAX)) (PreH2 : (ans <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n_2 <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n_2 >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  ((0 : Int) <= (Z.rem i n_2))

noncomputable def solver_entail_wit_5_1_red : Prop :=
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < (2 * n_2)) ” &&
  “ ((0 : Int) <= (next_green - i)) ” &&
  “ ((next_green - i) <= n_2) ” &&
  “ ((-1) <= next_green) ” &&
  “ (next_green < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights (i - 1) (next_green - i) next_green) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 114 lights (i - 1) (next_green - i) next_green) ” &&
  “ ((next_green - i) <= n_2) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_1_red_split_goal_1 : Prop :=
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (TrafficScanState 114 lights (i - 1) (next_green - i) next_green)

noncomputable def solver_entail_wit_5_1_red_split_goal_2 : Prop :=
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  ((next_green - i) <= n_2)

noncomputable def solver_entail_wit_5_2_red : Prop :=
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= next_green) ” &&
  “ (next_green < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights (i - 1) ans next_green) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 114 lights (i - 1) ans next_green) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_2_red_split_goal_1 : Prop :=
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (TrafficScanState 114 lights (i - 1) ans next_green)

noncomputable def solver_entail_wit_5_3_red : Prop :=
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= i) ” &&
  “ (i < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights (i - 1) ans i) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 114 lights (i - 1) ans i) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_3_red_split_goal_1 : Prop :=
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (TrafficScanState 114 lights (i - 1) ans i)

noncomputable def solver_entail_wit_5_4_red : Prop :=
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= i) ” &&
  “ (i < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights (i - 1) ans i) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 114 lights (i - 1) ans i) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_4_red_split_goal_1 : Prop :=
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (TrafficScanState 114 lights (i - 1) ans i)

noncomputable def solver_entail_wit_5_5_red : Prop :=
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= next_green) ” &&
  “ (next_green < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights (i - 1) ans next_green) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 114 lights (i - 1) ans next_green) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_5_red_split_goal_1 : Prop :=
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (TrafficScanState 114 lights (i - 1) ans next_green)

noncomputable def solver_entail_wit_5_6_red : Prop :=
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) <= ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= next_green) ” &&
  “ (next_green < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights (i - 1) ans next_green) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) <= ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 114 lights (i - 1) ans next_green) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_6_red_split_goal_1 : Prop :=
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) <= ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (TrafficScanState 114 lights (i - 1) ans next_green)

noncomputable def solver_entail_wit_6_1_yellow : Prop :=
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < (2 * n_2)) ” &&
  “ ((0 : Int) <= (next_green - i)) ” &&
  “ ((next_green - i) <= n_2) ” &&
  “ ((-1) <= next_green) ” &&
  “ (next_green < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights (i - 1) (next_green - i) next_green) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 121 lights (i - 1) (next_green - i) next_green) ” &&
  “ ((next_green - i) <= n_2) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_1_yellow_split_goal_1 : Prop :=
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (TrafficScanState 121 lights (i - 1) (next_green - i) next_green)

noncomputable def solver_entail_wit_6_1_yellow_split_goal_2 : Prop :=
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  ((next_green - i) <= n_2)

noncomputable def solver_entail_wit_6_2_yellow : Prop :=
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= next_green) ” &&
  “ (next_green < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights (i - 1) ans next_green) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 121 lights (i - 1) ans next_green) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_2_yellow_split_goal_1 : Prop :=
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (TrafficScanState 121 lights (i - 1) ans next_green)

noncomputable def solver_entail_wit_6_3_yellow : Prop :=
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= i) ” &&
  “ (i < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights (i - 1) ans i) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 121 lights (i - 1) ans i) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_3_yellow_split_goal_1 : Prop :=
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (TrafficScanState 121 lights (i - 1) ans i)

noncomputable def solver_entail_wit_6_4_yellow : Prop :=
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= i) ” &&
  “ (i < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights (i - 1) ans i) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 121 lights (i - 1) ans i) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_4_yellow_split_goal_1 : Prop :=
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (TrafficScanState 121 lights (i - 1) ans i)

noncomputable def solver_entail_wit_6_5_yellow : Prop :=
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= next_green) ” &&
  “ (next_green < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights (i - 1) ans next_green) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 121 lights (i - 1) ans next_green) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_5_yellow_split_goal_1 : Prop :=
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (TrafficScanState 121 lights (i - 1) ans next_green)

noncomputable def solver_entail_wit_6_6_yellow : Prop :=
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) <= ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= next_green) ” &&
  “ (next_green < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights (i - 1) ans next_green) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) <= ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 121 lights (i - 1) ans next_green) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_6_yellow_split_goal_1 : Prop :=
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) <= ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (TrafficScanState 121 lights (i - 1) ans next_green)

noncomputable def solver_return_wit_1_red : Prop :=
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (n_2 = ((@Zlength Int) (lights)))) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= 200000)) (PreH5 : (c_2 = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c_2 lights)) (PreH8 : ((-1) <= i)) (PreH9 : (i < (2 * n_2))) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= n_2)) (PreH12 : ((-1) <= next_green)) (PreH13 : (next_green < (2 * n_2))) (PreH14 : (TrafficScanState c_2 lights i ans next_green)) (PreH15 : (c ≠ 103)) (PreH16 : (n = ((@Zlength Int) (lights)))) (PreH17 : (1 <= ((@Zlength Int) (lights)))) (PreH18 : (((@Zlength Int) (lights)) <= 200000)) (PreH19 : (c = 114)) (PreH20 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH21 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (Spec c lights ans) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (n_2 = ((@Zlength Int) (lights)))) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= 200000)) (PreH5 : (c_2 = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c_2 lights)) (PreH8 : ((-1) <= i)) (PreH9 : (i < (2 * n_2))) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= n_2)) (PreH12 : ((-1) <= next_green)) (PreH13 : (next_green < (2 * n_2))) (PreH14 : (TrafficScanState c_2 lights i ans next_green)) (PreH15 : (c ≠ 103)) (PreH16 : (n = ((@Zlength Int) (lights)))) (PreH17 : (1 <= ((@Zlength Int) (lights)))) (PreH18 : (((@Zlength Int) (lights)) <= 200000)) (PreH19 : (c = 114)) (PreH20 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH21 : (Pre c lights)) ,
  TT && emp 
|--
  “ (Spec 114 lights ans) ”
  &&  emp
)

noncomputable def solver_return_wit_1_red_split_goal_1 : Prop :=
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (n_2 = ((@Zlength Int) (lights)))) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= 200000)) (PreH5 : (c_2 = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c_2 lights)) (PreH8 : ((-1) <= i)) (PreH9 : (i < (2 * n_2))) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= n_2)) (PreH12 : ((-1) <= next_green)) (PreH13 : (next_green < (2 * n_2))) (PreH14 : (TrafficScanState c_2 lights i ans next_green)) (PreH15 : (c ≠ 103)) (PreH16 : (n = ((@Zlength Int) (lights)))) (PreH17 : (1 <= ((@Zlength Int) (lights)))) (PreH18 : (((@Zlength Int) (lights)) <= 200000)) (PreH19 : (c = 114)) (PreH20 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH21 : (Pre c lights)) ,
  (Spec 114 lights ans)

noncomputable def solver_return_wit_2_yellow : Prop :=
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (n_2 = ((@Zlength Int) (lights)))) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= 200000)) (PreH5 : (c_2 = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c_2 lights)) (PreH8 : ((-1) <= i)) (PreH9 : (i < (2 * n_2))) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= n_2)) (PreH12 : ((-1) <= next_green)) (PreH13 : (next_green < (2 * n_2))) (PreH14 : (TrafficScanState c_2 lights i ans next_green)) (PreH15 : (c ≠ 103)) (PreH16 : (n = ((@Zlength Int) (lights)))) (PreH17 : (1 <= ((@Zlength Int) (lights)))) (PreH18 : (((@Zlength Int) (lights)) <= 200000)) (PreH19 : (c = 121)) (PreH20 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH21 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (Spec c lights ans) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (n_2 = ((@Zlength Int) (lights)))) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= 200000)) (PreH5 : (c_2 = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c_2 lights)) (PreH8 : ((-1) <= i)) (PreH9 : (i < (2 * n_2))) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= n_2)) (PreH12 : ((-1) <= next_green)) (PreH13 : (next_green < (2 * n_2))) (PreH14 : (TrafficScanState c_2 lights i ans next_green)) (PreH15 : (c ≠ 103)) (PreH16 : (n = ((@Zlength Int) (lights)))) (PreH17 : (1 <= ((@Zlength Int) (lights)))) (PreH18 : (((@Zlength Int) (lights)) <= 200000)) (PreH19 : (c = 121)) (PreH20 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH21 : (Pre c lights)) ,
  TT && emp 
|--
  “ (Spec 121 lights ans) ”
  &&  emp
)

noncomputable def solver_return_wit_2_yellow_split_goal_1 : Prop :=
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (n_2 = ((@Zlength Int) (lights)))) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= 200000)) (PreH5 : (c_2 = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c_2 lights)) (PreH8 : ((-1) <= i)) (PreH9 : (i < (2 * n_2))) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= n_2)) (PreH12 : ((-1) <= next_green)) (PreH13 : (next_green < (2 * n_2))) (PreH14 : (TrafficScanState c_2 lights i ans next_green)) (PreH15 : (c ≠ 103)) (PreH16 : (n = ((@Zlength Int) (lights)))) (PreH17 : (1 <= ((@Zlength Int) (lights)))) (PreH18 : (((@Zlength Int) (lights)) <= 200000)) (PreH19 : (c = 121)) (PreH20 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH21 : (Pre c lights)) ,
  (Spec 121 lights ans)

noncomputable def solver_return_wit_3_green : Prop :=
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c = 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 103)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (Spec c lights (0 : Int)) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : (c = 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 103)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  TT && emp 
|--
  “ (Spec 103 lights (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_3_green_split_goal_1 : Prop :=
  forall (lights : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : (c = 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 103)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  (Spec 103 lights (0 : Int))

noncomputable def solver_partial_solve_wit_1_red : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.rem i n_2))) (PreH2 : ((Z.rem i n_2) < n_2)) (PreH3 : (next_green <= INT_MAX)) (PreH4 : (ans <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= (0 : Int))) (PreH8 : (n_2 = ((@Zlength Int) (lights)))) (PreH9 : (1 <= n_2)) (PreH10 : (n_2 <= 200000)) (PreH11 : (c_2 = 114)) (PreH12 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH13 : (Pre c_2 lights)) (PreH14 : ((-1) <= i)) (PreH15 : (i < (2 * n_2))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans <= n_2)) (PreH18 : ((-1) <= next_green)) (PreH19 : (next_green < (2 * n_2))) (PreH20 : (TrafficScanState c_2 lights i ans next_green)) (PreH21 : (c ≠ 103)) (PreH22 : (n = ((@Zlength Int) (lights)))) (PreH23 : (1 <= ((@Zlength Int) (lights)))) (PreH24 : (((@Zlength Int) (lights)) <= 200000)) (PreH25 : (c = 114)) (PreH26 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH27 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((0 : Int) <= (Z.rem i n_2)) ” &&
  “ ((Z.rem i n_2) < n_2) ” &&
  “ (next_green <= INT_MAX) ” &&
  “ (ans <= INT_MAX) ” &&
  “ (next_green >= INT_MIN) ” &&
  “ (ans >= INT_MIN) ” &&
  “ (i >= (0 : Int)) ” &&
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= i) ” &&
  “ (i < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= next_green) ” &&
  “ (next_green < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights i ans next_green) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (((s + ((Z.rem i n_2) * sizeof(CHAR)))) # Char |-> ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s (Z.rem i n_2) (0 : Int) (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)

noncomputable def solver_partial_solve_wit_2_yellow : Prop :=
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.rem i n_2))) (PreH2 : ((Z.rem i n_2) < n_2)) (PreH3 : (next_green <= INT_MAX)) (PreH4 : (ans <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= (0 : Int))) (PreH8 : (n_2 = ((@Zlength Int) (lights)))) (PreH9 : (1 <= n_2)) (PreH10 : (n_2 <= 200000)) (PreH11 : (c_2 = 121)) (PreH12 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH13 : (Pre c_2 lights)) (PreH14 : ((-1) <= i)) (PreH15 : (i < (2 * n_2))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans <= n_2)) (PreH18 : ((-1) <= next_green)) (PreH19 : (next_green < (2 * n_2))) (PreH20 : (TrafficScanState c_2 lights i ans next_green)) (PreH21 : (c ≠ 103)) (PreH22 : (n = ((@Zlength Int) (lights)))) (PreH23 : (1 <= ((@Zlength Int) (lights)))) (PreH24 : (((@Zlength Int) (lights)) <= 200000)) (PreH25 : (c = 121)) (PreH26 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH27 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((0 : Int) <= (Z.rem i n_2)) ” &&
  “ ((Z.rem i n_2) < n_2) ” &&
  “ (next_green <= INT_MAX) ” &&
  “ (ans <= INT_MAX) ” &&
  “ (next_green >= INT_MIN) ” &&
  “ (ans >= INT_MIN) ” &&
  “ (i >= (0 : Int)) ” &&
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= i) ” &&
  “ (i < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= next_green) ” &&
  “ (next_green < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights i ans next_green) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (((s + ((Z.rem i n_2) * sizeof(CHAR)))) # Char |-> ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s (Z.rem i n_2) (0 : Int) (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)


structure VC_Correct : Type where
  proof_of_solver_safety_wit_1_red : solver_safety_wit_1_red
  proof_of_solver_safety_wit_2_yellow : solver_safety_wit_2_yellow
  proof_of_solver_safety_wit_3_green : solver_safety_wit_3_green
  proof_of_solver_safety_wit_4_red : solver_safety_wit_4_red
  proof_of_solver_safety_wit_5_yellow : solver_safety_wit_5_yellow
  proof_of_solver_safety_wit_6_green : solver_safety_wit_6_green
  proof_of_solver_safety_wit_7_green : solver_safety_wit_7_green
  proof_of_solver_safety_wit_8_red : solver_safety_wit_8_red
  proof_of_solver_safety_wit_9_red : solver_safety_wit_9_red
  proof_of_solver_safety_wit_10_yellow : solver_safety_wit_10_yellow
  proof_of_solver_safety_wit_11_yellow : solver_safety_wit_11_yellow
  proof_of_solver_safety_wit_12_red : solver_safety_wit_12_red
  proof_of_solver_safety_wit_13_yellow : solver_safety_wit_13_yellow
  proof_of_solver_safety_wit_14_red : solver_safety_wit_14_red
  proof_of_solver_safety_wit_15_red : solver_safety_wit_15_red
  proof_of_solver_safety_wit_16_red : solver_safety_wit_16_red
  proof_of_solver_safety_wit_17_red : solver_safety_wit_17_red
  proof_of_solver_safety_wit_18_yellow : solver_safety_wit_18_yellow
  proof_of_solver_safety_wit_19_yellow : solver_safety_wit_19_yellow
  proof_of_solver_safety_wit_20_yellow : solver_safety_wit_20_yellow
  proof_of_solver_safety_wit_21_yellow : solver_safety_wit_21_yellow
  proof_of_solver_safety_wit_22_red : solver_safety_wit_22_red
  proof_of_solver_safety_wit_23_yellow : solver_safety_wit_23_yellow
  proof_of_solver_safety_wit_24_red : solver_safety_wit_24_red
  proof_of_solver_safety_wit_25_yellow : solver_safety_wit_25_yellow
  proof_of_solver_safety_wit_26_red : solver_safety_wit_26_red
  proof_of_solver_safety_wit_27_yellow : solver_safety_wit_27_yellow
  proof_of_solver_safety_wit_28_yellow : solver_safety_wit_28_yellow
  proof_of_solver_safety_wit_29_red : solver_safety_wit_29_red
  proof_of_solver_safety_wit_30_red : solver_safety_wit_30_red
  proof_of_solver_safety_wit_31_yellow : solver_safety_wit_31_yellow
  proof_of_solver_safety_wit_32_red : solver_safety_wit_32_red
  proof_of_solver_safety_wit_33_yellow : solver_safety_wit_33_yellow
  proof_of_solver_safety_wit_34_red : solver_safety_wit_34_red
  proof_of_solver_safety_wit_35_red : solver_safety_wit_35_red
  proof_of_solver_safety_wit_36_yellow : solver_safety_wit_36_yellow
  proof_of_solver_safety_wit_37_yellow : solver_safety_wit_37_yellow
  proof_of_solver_safety_wit_38_yellow : solver_safety_wit_38_yellow
  proof_of_solver_safety_wit_39_yellow : solver_safety_wit_39_yellow
  proof_of_solver_safety_wit_40_red : solver_safety_wit_40_red
  proof_of_solver_safety_wit_41_red : solver_safety_wit_41_red
  proof_of_solver_safety_wit_42_yellow : solver_safety_wit_42_yellow
  proof_of_solver_safety_wit_43_yellow : solver_safety_wit_43_yellow
  proof_of_solver_safety_wit_44_red : solver_safety_wit_44_red
  proof_of_solver_safety_wit_45_red : solver_safety_wit_45_red
  proof_of_solver_safety_wit_46_red : solver_safety_wit_46_red
  proof_of_solver_safety_wit_47_red : solver_safety_wit_47_red
  proof_of_solver_safety_wit_48_yellow : solver_safety_wit_48_yellow
  proof_of_solver_safety_wit_49_yellow : solver_safety_wit_49_yellow
  proof_of_solver_safety_wit_50_red : solver_safety_wit_50_red
  proof_of_solver_safety_wit_51_red : solver_safety_wit_51_red
  proof_of_solver_safety_wit_52_yellow : solver_safety_wit_52_yellow
  proof_of_solver_safety_wit_53_yellow : solver_safety_wit_53_yellow
  proof_of_solver_safety_wit_54_red : solver_safety_wit_54_red
  proof_of_solver_safety_wit_55_red : solver_safety_wit_55_red
  proof_of_solver_safety_wit_56_yellow : solver_safety_wit_56_yellow
  proof_of_solver_safety_wit_57_yellow : solver_safety_wit_57_yellow
  proof_of_solver_partial_solve_wit_1_red : solver_partial_solve_wit_1_red
  proof_of_solver_partial_solve_wit_2_yellow : solver_partial_solve_wit_2_yellow
  proof_of_solver_entail_wit_1_red : solver_entail_wit_1_red
  proof_of_solver_entail_wit_2_yellow : solver_entail_wit_2_yellow
  proof_of_solver_entail_wit_3_red : solver_entail_wit_3_red
  proof_of_solver_entail_wit_4_yellow : solver_entail_wit_4_yellow
  proof_of_solver_entail_wit_5_1_red : solver_entail_wit_5_1_red
  proof_of_solver_entail_wit_5_2_red : solver_entail_wit_5_2_red
  proof_of_solver_entail_wit_5_3_red : solver_entail_wit_5_3_red
  proof_of_solver_entail_wit_5_4_red : solver_entail_wit_5_4_red
  proof_of_solver_entail_wit_5_5_red : solver_entail_wit_5_5_red
  proof_of_solver_entail_wit_5_6_red : solver_entail_wit_5_6_red
  proof_of_solver_entail_wit_6_1_yellow : solver_entail_wit_6_1_yellow
  proof_of_solver_entail_wit_6_2_yellow : solver_entail_wit_6_2_yellow
  proof_of_solver_entail_wit_6_3_yellow : solver_entail_wit_6_3_yellow
  proof_of_solver_entail_wit_6_4_yellow : solver_entail_wit_6_4_yellow
  proof_of_solver_entail_wit_6_5_yellow : solver_entail_wit_6_5_yellow
  proof_of_solver_entail_wit_6_6_yellow : solver_entail_wit_6_6_yellow
  proof_of_solver_return_wit_1_red : solver_return_wit_1_red
  proof_of_solver_return_wit_2_yellow : solver_return_wit_2_yellow
  proof_of_solver_return_wit_3_green : solver_return_wit_3_green

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_goal
