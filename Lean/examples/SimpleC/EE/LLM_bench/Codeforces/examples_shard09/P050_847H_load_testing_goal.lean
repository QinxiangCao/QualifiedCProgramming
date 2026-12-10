import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_lib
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
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full inc n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full a n values)
  ** (int64Array.undef_full inc n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (((inc + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** (int64Array.undef_seg inc 1 n)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg inc (0 : Int) (i + 1) (inc_values ++ ((Znth i values (0 : Int)) :: (@List.nil Int))))
  ** (int64Array.undef_seg inc (i + 1) n)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg inc (0 : Int) (i + 1) (inc_values ++ ((Znth i values (0 : Int)) :: (@List.nil Int))))
  ** (int64Array.undef_seg inc (i + 1) n)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg inc (0 : Int) (i + 1) (inc_values ++ (((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1) :: (@List.nil Int))))
  ** (int64Array.undef_seg inc (i + 1) n)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg inc (0 : Int) (i + 1) (inc_values ++ (((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1) :: (@List.nil Int))))
  ** (int64Array.undef_seg inc (i + 1) n)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (inc_values)) = i)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg inc (0 : Int) i inc_values)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.undef_seg inc i n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (inc_values)) = i)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg inc (0 : Int) i inc_values)
  ** (int64Array.undef_seg inc i n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (inc_values)) = i)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.seg inc (0 : Int) i inc_values)
  ** (int64Array.undef_seg inc i n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (inc_values)) = i)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg inc (0 : Int) i inc_values)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.undef_seg inc i n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg inc (0 : Int) i inc_values)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.undef_seg inc i n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg inc (0 : Int) i inc_values)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.undef_seg inc i n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_14 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg inc (0 : Int) i inc_values)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.undef_seg inc i n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg inc (0 : Int) i inc_values)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.undef_seg inc i n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def solver_safety_wit_17 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def solver_safety_wit_19 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (int64Array.undef_seg dec (0 : Int) (n - 1))
  ** (((dec + ((n - 1) * sizeof(INT64)))) # Int64 |-> ((Znth (n - 1) values (0 : Int))))
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((n - 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 2)) ”

noncomputable def solver_safety_wit_21 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (int64Array.undef_seg dec (0 : Int) (n - 1))
  ** (((dec + ((n - 1) * sizeof(INT64)))) # Int64 |-> ((Znth (n - 1) values (0 : Int))))
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_22 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : ((-1) <= i)) (PreH8 : (i <= (n - 2))) (PreH9 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_seg dec (0 : Int) (i + 1))
  ** (int64Array.seg dec (i + 1) n dec_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_23 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.undef_seg dec (0 : Int) i)
  ** (((dec + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.full a n values)
  ** (int64Array.seg dec (i + 1) n dec_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_24 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.undef_seg dec (0 : Int) i)
  ** (((dec + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.full a n values)
  ** (int64Array.seg dec (i + 1) n dec_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_25 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.undef_seg dec (0 : Int) i)
  ** (((dec + (i * sizeof(INT64)))) # Int64 |-> (((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1)))
  ** (int64Array.seg dec (i + 1) n dec_values)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_26 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.undef_seg dec (0 : Int) i)
  ** (((dec + (i * sizeof(INT64)))) # Int64 |-> (((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1)))
  ** (int64Array.seg dec (i + 1) n dec_values)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_27 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2))) (PreH10 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg dec (i + 1) n dec_values)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_seg dec (0 : Int) (i + 1))
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_28 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2))) (PreH10 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_seg dec (0 : Int) (i + 1))
  ** (int64Array.seg dec (i + 1) n dec_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_29 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2))) (PreH10 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_seg dec (0 : Int) (i + 1))
  ** (int64Array.seg dec (i + 1) n dec_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_30 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2))) (PreH10 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg dec (i + 1) n dec_values)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_seg dec (0 : Int) (i + 1))
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_31 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg dec (i + 1) n dec_values)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_seg dec (0 : Int) (i + 1))
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_32 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg dec (i + 1) n dec_values)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_seg dec (0 : Int) (i + 1))
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_33 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg dec (i + 1) n dec_values)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_seg dec (0 : Int) (i + 1))
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_34 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg dec (i + 1) n dec_values)
  ** (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_seg dec (0 : Int) (i + 1))
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_35 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_36 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full dec n dec_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (((Znth (0 : Int) inc_values (0 : Int)) - (Znth (0 : Int) values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (0 : Int) inc_values (0 : Int)) - (Znth (0 : Int) values (0 : Int)))) ”

noncomputable def solver_safety_wit_37 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_38 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.full inc n inc_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_39 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (((Znth (0 : Int) inc_values (0 : Int)) - (Znth (0 : Int) values (0 : Int)))))
  ** (int64Array.undef_seg pre 1 n)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full dec n dec_values)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_40 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.seg pre (0 : Int) (i + 1) (pre_values ++ (((Znth ((i - 1) - (0 : Int)) pre_values (0 : Int)) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) :: (@List.nil Int))))
  ** (int64Array.undef_seg pre (i + 1) n)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full dec n dec_values)
  ** (int64Array.undef_full suf n)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_41 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.seg pre (0 : Int) (i + 1) (pre_values ++ (((Znth ((i - 1) - (0 : Int)) pre_values (0 : Int)) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) :: (@List.nil Int))))
  ** (int64Array.undef_seg pre (i + 1) n)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full dec n dec_values)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_42 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.seg pre (0 : Int) i pre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full dec n dec_values)
  ** (int64Array.undef_seg pre i n)
  ** (int64Array.undef_full suf n)
|--
  “ (((Znth ((i - 1) - (0 : Int)) pre_values (0 : Int)) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((i - 1) - (0 : Int)) pre_values (0 : Int)) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))) ”

noncomputable def solver_safety_wit_43 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.seg pre (0 : Int) i pre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full dec n dec_values)
  ** (int64Array.undef_seg pre i n)
  ** (int64Array.undef_full suf n)
|--
  “ (((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) ”

noncomputable def solver_safety_wit_44 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.seg pre (0 : Int) i pre_values)
  ** (int64Array.undef_seg pre i n)
  ** (int64Array.undef_full suf n)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_45 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.seg pre (0 : Int) i pre_values)
  ** (int64Array.undef_seg pre i n)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_46 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : (((@Zlength Int) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_full suf n)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def solver_safety_wit_47 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : (((@Zlength Int) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_48 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : (((@Zlength Int) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_full suf n)
|--
  “ (((Znth (n - 1) dec_values (0 : Int)) - (Znth (n - 1) values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (n - 1) dec_values (0 : Int)) - (Znth (n - 1) values (0 : Int)))) ”

noncomputable def solver_safety_wit_49 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : (((@Zlength Int) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full dec n dec_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_full suf n)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def solver_safety_wit_50 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : (((@Zlength Int) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_full suf n)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def solver_safety_wit_51 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : (((@Zlength Int) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_52 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : (((@Zlength Int) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full dec n dec_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_53 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : (((@Zlength Int) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (int64Array.undef_seg suf (0 : Int) (n - 1))
  ** (((suf + ((n - 1) * sizeof(INT64)))) # Int64 |-> (((Znth (n - 1) dec_values (0 : Int)) - (Znth (n - 1) values (0 : Int)))))
  ** (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full pre n pre_values)
|--
  “ ((n - 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 2)) ”

noncomputable def solver_safety_wit_54 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : (((@Zlength Int) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (int64Array.undef_seg suf (0 : Int) (n - 1))
  ** (((suf + ((n - 1) * sizeof(INT64)))) # Int64 |-> (((Znth (n - 1) dec_values (0 : Int)) - (Znth (n - 1) values (0 : Int)))))
  ** (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full pre n pre_values)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_55 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : (((@Zlength Int) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values)) (PreH11 : ((-1) <= i)) (PreH12 : (i <= (n - 2))) (PreH13 : (((@Zlength Int) (suf_values)) = ((n - i) - 1))) (PreH14 : (PartialSuffixCosts values dec_values suf_values)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_seg suf (0 : Int) (i + 1))
  ** (int64Array.seg suf (i + 1) n suf_values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_56 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (((@Zlength Int) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values)) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2))) (PreH14 : (((@Zlength Int) (suf_values)) = ((n - i) - 1))) (PreH15 : (PartialSuffixCosts values dec_values suf_values)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.undef_seg suf (0 : Int) i)
  ** (((suf + (i * sizeof(INT64)))) # Int64 |-> (((Znth ((i + 1) - (i + 1)) suf_values (0 : Int)) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))))
  ** (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.seg suf (i + 1) n suf_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full pre n pre_values)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_57 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (((@Zlength Int) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values)) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2))) (PreH14 : (((@Zlength Int) (suf_values)) = ((n - i) - 1))) (PreH15 : (PartialSuffixCosts values dec_values suf_values)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.undef_seg suf (0 : Int) i)
  ** (((suf + (i * sizeof(INT64)))) # Int64 |-> (((Znth ((i + 1) - (i + 1)) suf_values (0 : Int)) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))))
  ** (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.seg suf (i + 1) n suf_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full pre n pre_values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_58 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (((@Zlength Int) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values)) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2))) (PreH14 : (((@Zlength Int) (suf_values)) = ((n - i) - 1))) (PreH15 : (PartialSuffixCosts values dec_values suf_values)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.seg suf (i + 1) n suf_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_seg suf (0 : Int) (i + 1))
|--
  “ (((Znth ((i + 1) - (i + 1)) suf_values (0 : Int)) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((i + 1) - (i + 1)) suf_values (0 : Int)) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))) ”

noncomputable def solver_safety_wit_59 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (((@Zlength Int) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values)) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2))) (PreH14 : (((@Zlength Int) (suf_values)) = ((n - i) - 1))) (PreH15 : (PartialSuffixCosts values dec_values suf_values)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.seg suf (i + 1) n suf_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_seg suf (0 : Int) (i + 1))
|--
  “ (((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) ”

noncomputable def solver_safety_wit_60 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (((@Zlength Int) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values)) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2))) (PreH14 : (((@Zlength Int) (suf_values)) = ((n - i) - 1))) (PreH15 : (PartialSuffixCosts values dec_values suf_values)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_seg suf (0 : Int) (i + 1))
  ** (int64Array.seg suf (i + 1) n suf_values)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_61 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (((@Zlength Int) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values)) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2))) (PreH14 : (((@Zlength Int) (suf_values)) = ((n - i) - 1))) (PreH15 : (PartialSuffixCosts values dec_values suf_values)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_seg suf (0 : Int) (i + 1))
  ** (int64Array.seg suf (i + 1) n suf_values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_62 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : (((@Zlength Int) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values)) (PreH11 : (((@Zlength Int) (suf_values)) = n)) (PreH12 : (SuffixCosts values dec_values suf_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  ((( &( "best" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full suf n suf_values)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_63 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : (((@Zlength Int) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values)) (PreH11 : (((@Zlength Int) (suf_values)) = n)) (PreH12 : (SuffixCosts values dec_values suf_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  ((( &( "best" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full suf n suf_values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_64 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : (((@Zlength Int) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values)) (PreH11 : (((@Zlength Int) (suf_values)) = n)) (PreH12 : (SuffixCosts values dec_values suf_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int64 |-> ((-1)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full suf n suf_values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_65 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "cost" ) )) # Int64 |->_)
  ** ((( &( "peak" ) )) # Int64 |-> ((Znth i inc_values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))) ”

noncomputable def solver_safety_wit_66 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "cost" ) )) # Int64 |->_)
  ** ((( &( "peak" ) )) # Int64 |-> ((Znth i inc_values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ (((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) ”

noncomputable def solver_safety_wit_67 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "cost" ) )) # Int64 |->_)
  ** ((( &( "peak" ) )) # Int64 |-> ((Znth i inc_values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))) ”

noncomputable def solver_safety_wit_68 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "cost" ) )) # Int64 |->_)
  ** ((( &( "peak" ) )) # Int64 |-> ((Znth i inc_values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ (((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) ”

noncomputable def solver_safety_wit_69 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "cost" ) )) # Int64 |->_)
  ** (int64Array.full dec n dec_values)
  ** ((( &( "peak" ) )) # Int64 |-> ((Znth i inc_values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ ((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))) ”

noncomputable def solver_safety_wit_70 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "cost" ) )) # Int64 |->_)
  ** (int64Array.full dec n dec_values)
  ** ((( &( "peak" ) )) # Int64 |-> ((Znth i inc_values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ (((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) ”

noncomputable def solver_safety_wit_71 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "cost" ) )) # Int64 |->_)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** ((( &( "peak" ) )) # Int64 |-> ((Znth i inc_values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> (best))
  ** (int64Array.full a n values)
|--
  “ (((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int)))) ”

noncomputable def solver_safety_wit_72 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "cost" ) )) # Int64 |->_)
  ** ((( &( "peak" ) )) # Int64 |-> ((Znth i dec_values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))) ”

noncomputable def solver_safety_wit_73 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "cost" ) )) # Int64 |->_)
  ** ((( &( "peak" ) )) # Int64 |-> ((Znth i dec_values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ (((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) ”

noncomputable def solver_safety_wit_74 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "cost" ) )) # Int64 |->_)
  ** ((( &( "peak" ) )) # Int64 |-> ((Znth i dec_values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))) ”

noncomputable def solver_safety_wit_75 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "cost" ) )) # Int64 |->_)
  ** ((( &( "peak" ) )) # Int64 |-> ((Znth i dec_values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ (((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) ”

noncomputable def solver_safety_wit_76 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "cost" ) )) # Int64 |->_)
  ** (int64Array.full dec n dec_values)
  ** ((( &( "peak" ) )) # Int64 |-> ((Znth i dec_values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ ((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))) ”

noncomputable def solver_safety_wit_77 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "cost" ) )) # Int64 |->_)
  ** (int64Array.full dec n dec_values)
  ** ((( &( "peak" ) )) # Int64 |-> ((Znth i dec_values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ (((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) ”

noncomputable def solver_safety_wit_78 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "cost" ) )) # Int64 |->_)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** ((( &( "peak" ) )) # Int64 |-> ((Znth i dec_values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> (best))
  ** (int64Array.full a n values)
|--
  “ (((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int)))) ”

noncomputable def solver_safety_wit_79 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "cost" ) )) # Int64 |-> ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))))
  ** ((( &( "peak" ) )) # Int64 |-> ((Znth i inc_values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_80 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "cost" ) )) # Int64 |-> ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))))
  ** ((( &( "peak" ) )) # Int64 |-> ((Znth i dec_values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_81 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : (((@Zlength Int) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : (((@Zlength Int) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values)) (PreH14 : (((@Zlength Int) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_82 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : (((@Zlength Int) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : (((@Zlength Int) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values)) (PreH14 : (((@Zlength Int) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_83 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : (((@Zlength Int) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : (((@Zlength Int) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values)) (PreH14 : (((@Zlength Int) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_84 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : (((@Zlength Int) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : (((@Zlength Int) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values)) (PreH14 : (((@Zlength Int) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_85 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_86 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_87 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_88 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_89 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_90 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_91 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_92 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "inc" ) )) # Ptr |-> (inc))
  ** ((( &( "dec" ) )) # Ptr |-> (dec))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "suf" ) )) # Ptr |-> (suf))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best" ) )) # Int64 |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  (((inc + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** (int64Array.undef_seg inc 1 n)
  ** (int64Array.full a n values)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  EX inc_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (inc_values)) = 1) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ”
  &&  (int64Array.full a n values)
  ** (int64Array.seg inc (0 : Int) 1 inc_values)
  ** (int64Array.undef_seg inc 1 n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
) ∨
(
forall (values : (List Int)) (n : Int) (inc : Int) ,
forall (PreH1 : ((Znth (0 : Int) values (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth (0 : Int) values (0 : Int)) >= (-9223372036854775808))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH6 : (n = ((@Zlength Int) (values)))) ,
  (((inc + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
|--
  EX inc_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (inc_values)) = 1) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ”
  &&  (int64Array.seg inc (0 : Int) 1 inc_values)
)

noncomputable def solver_entail_wit_2_1 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg inc (0 : Int) (i + 1) (inc_values ++ ((Znth i values (0 : Int)) :: (@List.nil Int))))
  ** (int64Array.undef_seg inc (i + 1) n)
  ** (int64Array.full a n values)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  EX inc_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (inc_values_2)) = (i + 1)) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000))) ”
  &&  (int64Array.full a n values)
  ** (int64Array.seg inc (0 : Int) (i + 1) inc_values_2)
  ** (int64Array.undef_seg inc (i + 1) n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
) ∨
(
forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k (inc_values ++ ((Znth i values (0 : Int)) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (inc_values ++ ((Znth i values (0 : Int)) :: (@List.nil Int))) (0 : Int)) <= 1000100000))) ” &&
  “ (LeftProfilePrefix values (inc_values ++ ((Znth i values (0 : Int)) :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((inc_values ++ ((Znth i values (0 : Int)) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k (inc_values ++ ((Znth i values (0 : Int)) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (inc_values ++ ((Znth i values (0 : Int)) :: (@List.nil Int))) (0 : Int)) <= 1000100000)))

noncomputable def solver_entail_wit_2_1_split_goal_2 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (LeftProfilePrefix values (inc_values ++ ((Znth i values (0 : Int)) :: (@List.nil Int))))

noncomputable def solver_entail_wit_2_1_split_goal_3 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (((@Zlength Int) ((inc_values ++ ((Znth i values (0 : Int)) :: (@List.nil Int))))) = (i + 1))

noncomputable def solver_entail_wit_2_2 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg inc (0 : Int) (i + 1) (inc_values ++ (((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1) :: (@List.nil Int))))
  ** (int64Array.undef_seg inc (i + 1) n)
  ** (int64Array.full a n values)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  EX inc_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (inc_values_2)) = (i + 1)) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000))) ”
  &&  (int64Array.full a n values)
  ** (int64Array.seg inc (0 : Int) (i + 1) inc_values_2)
  ** (int64Array.undef_seg inc (i + 1) n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
) ∨
(
forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k (inc_values ++ (((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (inc_values ++ (((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1) :: (@List.nil Int))) (0 : Int)) <= 1000100000))) ” &&
  “ (LeftProfilePrefix values (inc_values ++ (((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1) :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((inc_values ++ (((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k (inc_values ++ (((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (inc_values ++ (((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1) :: (@List.nil Int))) (0 : Int)) <= 1000100000)))

noncomputable def solver_entail_wit_2_2_split_goal_2 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (LeftProfilePrefix values (inc_values ++ (((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1) :: (@List.nil Int))))

noncomputable def solver_entail_wit_2_2_split_goal_3 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (((@Zlength Int) ((inc_values ++ (((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1) :: (@List.nil Int))))) = (i + 1))

noncomputable def solver_entail_wit_3 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (inc_values)) = i)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.full a n values)
  ** (int64Array.seg inc (0 : Int) i inc_values)
  ** (int64Array.undef_seg inc i n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  EX inc_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000))) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values_2)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
) ∨
(
forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (inc_values)) = i)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (inc_values)) = i)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))

noncomputable def solver_entail_wit_4 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.undef_seg dec (0 : Int) (n - 1))
  ** (((dec + ((n - 1) * sizeof(INT64)))) # Int64 |-> ((Znth (n - 1) values (0 : Int))))
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  EX inc_values_2 : (List Int), EX dec_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ ((-1) <= (n - 2)) ” &&
  “ ((n - 2) <= (n - 2)) ” &&
  “ (((@Zlength Int) (dec_values)) = ((n - (n - 2)) - 1)) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000))) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values_2)
  ** (int64Array.undef_seg dec (0 : Int) ((n - 2) + 1))
  ** (int64Array.seg dec ((n - 2) + 1) n dec_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
) ∨
(
forall (values : (List Int)) (n : Int) (dec : Int) (inc_values : (List Int)) ,
forall (PreH1 : ((Znth (n - 1) values (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth (n - 1) values (0 : Int)) >= (-9223372036854775808))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (((dec + ((n - 1) * sizeof(INT64)))) # Int64 |-> ((Znth (n - 1) values (0 : Int))))
|--
  EX dec_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ ((-1) <= (n - 2)) ” &&
  “ ((n - 2) <= (n - 2)) ” &&
  “ (((@Zlength Int) (dec_values)) = ((n - (n - 2)) - 1)) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000))) ”
  &&  (int64Array.seg dec ((n - 2) + 1) n dec_values)
)

noncomputable def solver_entail_wit_5_1 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.undef_seg dec (0 : Int) i)
  ** (((dec + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.full a n values)
  ** (int64Array.seg dec (i + 1) n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) <= (n - 2)) ” &&
  “ (((@Zlength Int) (dec_values_2)) = ((n - (i - 1)) - 1)) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values_2)))) -> ((1 <= (Znth k dec_values_2 (0 : Int))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000))) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values_2)
  ** (int64Array.undef_seg dec (0 : Int) ((i - 1) + 1))
  ** (int64Array.seg dec ((i - 1) + 1) n dec_values_2)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
) ∨
(
forall (values : (List Int)) (n : Int) (dec : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth i values (0 : Int)) >= (-9223372036854775808))) (PreH3 : ((Znth i values (0 : Int)) > ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : ((-1) <= i)) (PreH12 : (i <= (n - 2))) (PreH13 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH14 : (RightProfileSuffix values dec_values)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (((dec + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.seg dec (i + 1) n dec_values)
|--
  EX dec_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) <= (n - 2)) ” &&
  “ (((@Zlength Int) (dec_values_2)) = ((n - (i - 1)) - 1)) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values_2)))) -> ((1 <= (Znth k dec_values_2 (0 : Int))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000))) ”
  &&  (int64Array.seg dec ((i - 1) + 1) n dec_values_2)
)

noncomputable def solver_entail_wit_5_2 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.undef_seg dec (0 : Int) i)
  ** (((dec + (i * sizeof(INT64)))) # Int64 |-> (((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1)))
  ** (int64Array.seg dec (i + 1) n dec_values)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) <= (n - 2)) ” &&
  “ (((@Zlength Int) (dec_values_2)) = ((n - (i - 1)) - 1)) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values_2)))) -> ((1 <= (Znth k dec_values_2 (0 : Int))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000))) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values_2)
  ** (int64Array.undef_seg dec (0 : Int) ((i - 1) + 1))
  ** (int64Array.seg dec ((i - 1) + 1) n dec_values_2)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
) ∨
(
forall (values : (List Int)) (n : Int) (dec : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1) <= 9223372036854775807)) (PreH2 : (((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1) >= (-9223372036854775808))) (PreH3 : ((Znth i values (0 : Int)) <= ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : ((-1) <= i)) (PreH12 : (i <= (n - 2))) (PreH13 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH14 : (RightProfileSuffix values dec_values)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (((dec + (i * sizeof(INT64)))) # Int64 |-> (((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1)))
  ** (int64Array.seg dec (i + 1) n dec_values)
|--
  EX dec_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) <= (n - 2)) ” &&
  “ (((@Zlength Int) (dec_values_2)) = ((n - (i - 1)) - 1)) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values_2)))) -> ((1 <= (Znth k dec_values_2 (0 : Int))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000))) ”
  &&  (int64Array.seg dec ((i - 1) + 1) n dec_values_2)
)

noncomputable def solver_entail_wit_6 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2))) (PreH10 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_seg dec (0 : Int) (i + 1))
  ** (int64Array.seg dec (i + 1) n dec_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k dec_values_2 (0 : Int))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000))) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values_2)
  ** (int64Array.full dec n dec_values_2)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
) ∨
(
forall (values : (List Int)) (n : Int) (dec : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2))) (PreH10 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg dec (i + 1) n dec_values)
|--
  EX dec_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k dec_values_2 (0 : Int))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000))) ”
  &&  (int64Array.full dec n dec_values_2)
)

noncomputable def solver_entail_wit_7 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (((Znth (0 : Int) inc_values (0 : Int)) - (Znth (0 : Int) values (0 : Int)))))
  ** (int64Array.undef_seg pre 1 n)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.undef_full suf n)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = 1) ” &&
  “ (PartialPrefixCosts values inc_values_2 pre_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000))) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values_2)
  ** (int64Array.full dec n dec_values_2)
  ** (int64Array.seg pre (0 : Int) 1 pre_values)
  ** (int64Array.undef_seg pre 1 n)
  ** (int64Array.undef_full suf n)
) ∨
(
forall (values : (List Int)) (n : Int) (pre : Int) (inc_values : (List Int)) (dec_values : (List Int)) ,
forall (PreH1 : (((Znth (0 : Int) inc_values (0 : Int)) - (Znth (0 : Int) values (0 : Int))) <= 9223372036854775807)) (PreH2 : (((Znth (0 : Int) inc_values (0 : Int)) - (Znth (0 : Int) values (0 : Int))) >= (-9223372036854775808))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (((Znth (0 : Int) inc_values (0 : Int)) - (Znth (0 : Int) values (0 : Int)))))
|--
  EX pre_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = 1) ” &&
  “ (PartialPrefixCosts values inc_values pre_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000))) ”
  &&  (int64Array.seg pre (0 : Int) 1 pre_values)
)

noncomputable def solver_entail_wit_8 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.seg pre (0 : Int) (i + 1) (pre_values ++ (((Znth ((i - 1) - (0 : Int)) pre_values (0 : Int)) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) :: (@List.nil Int))))
  ** (int64Array.undef_seg pre (i + 1) n)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.undef_full suf n)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (pre_values_2)) = (i + 1)) ” &&
  “ (PartialPrefixCosts values inc_values_2 pre_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k pre_values_2 (0 : Int))) ∧ ((Znth k pre_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values_2)
  ** (int64Array.full dec n dec_values_2)
  ** (int64Array.seg pre (0 : Int) (i + 1) pre_values_2)
  ** (int64Array.undef_seg pre (i + 1) n)
  ** (int64Array.undef_full suf n)
) ∨
(
forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k (pre_values ++ (((Znth ((i - 1) - (0 : Int)) pre_values (0 : Int)) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (pre_values ++ (((Znth ((i - 1) - (0 : Int)) pre_values (0 : Int)) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) :: (@List.nil Int))) (0 : Int)) <= 100010000000000))) ” &&
  “ (PartialPrefixCosts values inc_values (pre_values ++ (((Znth ((i - 1) - (0 : Int)) pre_values (0 : Int)) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((pre_values ++ (((Znth ((i - 1) - (0 : Int)) pre_values (0 : Int)) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((0 : Int) <= (Znth k (pre_values ++ (((Znth ((i - 1) - (0 : Int)) pre_values (0 : Int)) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (pre_values ++ (((Znth ((i - 1) - (0 : Int)) pre_values (0 : Int)) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) :: (@List.nil Int))) (0 : Int)) <= 100010000000000)))

noncomputable def solver_entail_wit_8_split_goal_2 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (PartialPrefixCosts values inc_values (pre_values ++ (((Znth ((i - 1) - (0 : Int)) pre_values (0 : Int)) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) :: (@List.nil Int))))

noncomputable def solver_entail_wit_8_split_goal_3 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (((@Zlength Int) ((pre_values ++ (((Znth ((i - 1) - (0 : Int)) pre_values (0 : Int)) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) :: (@List.nil Int))))) = (i + 1))

noncomputable def solver_entail_wit_9 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.seg pre (0 : Int) i pre_values)
  ** (int64Array.undef_seg pre i n)
  ** (int64Array.undef_full suf n)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (((@Zlength Int) (pre_values_2)) = n) ” &&
  “ (PrefixCosts values inc_values_2 pre_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values_2 (0 : Int)))) ∧ ((Znth k pre_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values_2)
  ** (int64Array.full dec n dec_values_2)
  ** (int64Array.full pre n pre_values_2)
  ** (int64Array.undef_full suf n)
) ∨
(
forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000))) ” &&
  “ (PrefixCosts values inc_values pre_values) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))

noncomputable def solver_entail_wit_9_split_goal_2 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (PrefixCosts values inc_values pre_values)

noncomputable def solver_entail_wit_10 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : (((@Zlength Int) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.undef_seg suf (0 : Int) (n - 1))
  ** (((suf + ((n - 1) * sizeof(INT64)))) # Int64 |-> (((Znth (n - 1) dec_values (0 : Int)) - (Znth (n - 1) values (0 : Int)))))
  ** (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full pre n pre_values)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values_2 : (List Int), EX suf_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (((@Zlength Int) (pre_values_2)) = n) ” &&
  “ (PrefixCosts values inc_values_2 pre_values_2) ” &&
  “ ((-1) <= (n - 2)) ” &&
  “ ((n - 2) <= (n - 2)) ” &&
  “ (((@Zlength Int) (suf_values)) = ((n - (n - 2)) - 1)) ” &&
  “ (PartialSuffixCosts values dec_values_2 suf_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values_2 (0 : Int)))) ∧ ((Znth k pre_values_2 (0 : Int)) <= 100010000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values_2)
  ** (int64Array.full dec n dec_values_2)
  ** (int64Array.full pre n pre_values_2)
  ** (int64Array.undef_seg suf (0 : Int) ((n - 2) + 1))
  ** (int64Array.seg suf ((n - 2) + 1) n suf_values)
) ∨
(
forall (values : (List Int)) (n : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) ,
forall (PreH1 : (((Znth (n - 1) dec_values (0 : Int)) - (Znth (n - 1) values (0 : Int))) <= 9223372036854775807)) (PreH2 : (((Znth (n - 1) dec_values (0 : Int)) - (Znth (n - 1) values (0 : Int))) >= (-9223372036854775808))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (((suf + ((n - 1) * sizeof(INT64)))) # Int64 |-> (((Znth (n - 1) dec_values (0 : Int)) - (Znth (n - 1) values (0 : Int)))))
|--
  EX suf_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ ((-1) <= (n - 2)) ” &&
  “ ((n - 2) <= (n - 2)) ” &&
  “ (((@Zlength Int) (suf_values)) = ((n - (n - 2)) - 1)) ” &&
  “ (PartialSuffixCosts values dec_values suf_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (int64Array.seg suf ((n - 2) + 1) n suf_values)
)

noncomputable def solver_entail_wit_11 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (((@Zlength Int) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values)) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2))) (PreH14 : (((@Zlength Int) (suf_values)) = ((n - i) - 1))) (PreH15 : (PartialSuffixCosts values dec_values suf_values)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.undef_seg suf (0 : Int) i)
  ** (((suf + (i * sizeof(INT64)))) # Int64 |-> (((Znth ((i + 1) - (i + 1)) suf_values (0 : Int)) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))))
  ** (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.seg suf (i + 1) n suf_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full pre n pre_values)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values_2 : (List Int), EX suf_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (((@Zlength Int) (pre_values_2)) = n) ” &&
  “ (PrefixCosts values inc_values_2 pre_values_2) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) <= (n - 2)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = ((n - (i - 1)) - 1)) ” &&
  “ (PartialSuffixCosts values dec_values_2 suf_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values_2 (0 : Int)))) ∧ ((Znth k pre_values_2 (0 : Int)) <= 100010000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values_2)))) -> (((0 : Int) <= (Znth k suf_values_2 (0 : Int))) ∧ ((Znth k suf_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values_2)
  ** (int64Array.full dec n dec_values_2)
  ** (int64Array.full pre n pre_values_2)
  ** (int64Array.undef_seg suf (0 : Int) ((i - 1) + 1))
  ** (int64Array.seg suf ((i - 1) + 1) n suf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) ,
forall (PreH1 : (((Znth ((i + 1) - (i + 1)) suf_values (0 : Int)) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) <= 9223372036854775807)) (PreH2 : (((Znth ((i + 1) - (i + 1)) suf_values (0 : Int)) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) >= (-9223372036854775808))) (PreH3 : (i >= (0 : Int))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : (((@Zlength Int) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : (((@Zlength Int) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values)) (PreH14 : ((-1) <= i)) (PreH15 : (i <= (n - 2))) (PreH16 : (((@Zlength Int) (suf_values)) = ((n - i) - 1))) (PreH17 : (PartialSuffixCosts values dec_values suf_values)) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (((suf + (i * sizeof(INT64)))) # Int64 |-> (((Znth ((i + 1) - (i + 1)) suf_values (0 : Int)) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))))
  ** (int64Array.seg suf (i + 1) n suf_values)
|--
  EX suf_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) <= (n - 2)) ” &&
  “ (((@Zlength Int) (suf_values_2)) = ((n - (i - 1)) - 1)) ” &&
  “ (PartialSuffixCosts values dec_values suf_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values_2)))) -> (((0 : Int) <= (Znth k suf_values_2 (0 : Int))) ∧ ((Znth k suf_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (int64Array.seg suf ((i - 1) + 1) n suf_values_2)
)

noncomputable def solver_entail_wit_12 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (((@Zlength Int) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values)) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2))) (PreH14 : (((@Zlength Int) (suf_values)) = ((n - i) - 1))) (PreH15 : (PartialSuffixCosts values dec_values suf_values)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_seg suf (0 : Int) (i + 1))
  ** (int64Array.seg suf (i + 1) n suf_values)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values_2 : (List Int), EX suf_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (((@Zlength Int) (pre_values_2)) = n) ” &&
  “ (PrefixCosts values inc_values_2 pre_values_2) ” &&
  “ (((@Zlength Int) (suf_values_2)) = n) ” &&
  “ (SuffixCosts values dec_values_2 suf_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values_2 (0 : Int)))) ∧ ((Znth k pre_values_2 (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values_2 (0 : Int)))) ∧ ((Znth k suf_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values_2)
  ** (int64Array.full dec n dec_values_2)
  ** (int64Array.full pre n pre_values_2)
  ** (int64Array.full suf n suf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (((@Zlength Int) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values)) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2))) (PreH14 : (((@Zlength Int) (suf_values)) = ((n - i) - 1))) (PreH15 : (PartialSuffixCosts values dec_values suf_values)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.seg suf (i + 1) n suf_values)
|--
  EX suf_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ (((@Zlength Int) (suf_values_2)) = n) ” &&
  “ (SuffixCosts values dec_values suf_values_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values_2 (0 : Int)))) ∧ ((Znth k suf_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (int64Array.full suf n suf_values_2)
)

noncomputable def solver_entail_wit_13 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : (((@Zlength Int) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values)) (PreH11 : (((@Zlength Int) (suf_values)) = n)) (PreH12 : (SuffixCosts values dec_values suf_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full suf n suf_values)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values_2 : (List Int), EX suf_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (((@Zlength Int) (pre_values_2)) = n) ” &&
  “ (PrefixCosts values inc_values_2 pre_values_2) ” &&
  “ (((@Zlength Int) (suf_values_2)) = n) ” &&
  “ (SuffixCosts values dec_values_2 suf_values_2) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (BestPeakPrefix values inc_values_2 dec_values_2 pre_values_2 suf_values_2 (0 : Int) (-1)) ” &&
  “ ((-1) <= (-1)) ” &&
  “ ((-1) <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values_2 (0 : Int)))) ∧ ((Znth k pre_values_2 (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values_2 (0 : Int)))) ∧ ((Znth k suf_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values_2)
  ** (int64Array.full dec n dec_values_2)
  ** (int64Array.full pre n pre_values_2)
  ** (int64Array.full suf n suf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : (((@Zlength Int) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values)) (PreH11 : (((@Zlength Int) (suf_values)) = n)) (PreH12 : (SuffixCosts values dec_values suf_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  TT && emp 
|--
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values (0 : Int) (-1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_13_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : (((@Zlength Int) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values)) (PreH11 : (((@Zlength Int) (suf_values)) = n)) (PreH12 : (SuffixCosts values dec_values suf_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (BestPeakPrefix values inc_values dec_values pre_values suf_values (0 : Int) (-1))

noncomputable def solver_entail_wit_14_1 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : (((@Zlength Int) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : (((@Zlength Int) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values)) (PreH14 : (((@Zlength Int) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values_2 : (List Int), EX suf_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (((@Zlength Int) (pre_values_2)) = n) ” &&
  “ (PrefixCosts values inc_values_2 pre_values_2) ” &&
  “ (((@Zlength Int) (suf_values_2)) = n) ” &&
  “ (SuffixCosts values dec_values_2 suf_values_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (BestPeakPrefix values inc_values_2 dec_values_2 pre_values_2 suf_values_2 (i + 1) (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))) ” &&
  “ ((-1) <= (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))) ” &&
  “ ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values_2 (0 : Int)))) ∧ ((Znth k pre_values_2 (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values_2 (0 : Int)))) ∧ ((Znth k suf_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values_2)
  ** (int64Array.full dec n dec_values_2)
  ** (int64Array.full pre n pre_values_2)
  ** (int64Array.full suf n suf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : (((@Zlength Int) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : (((@Zlength Int) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values)) (PreH14 : (((@Zlength Int) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  TT && emp 
|--
  “ ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) <= 200020000000000) ” &&
  “ ((-1) <= (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1) (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_1_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : (((@Zlength Int) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : (((@Zlength Int) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values)) (PreH14 : (((@Zlength Int) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) <= 200020000000000)

noncomputable def solver_entail_wit_14_1_split_goal_2 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : (((@Zlength Int) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : (((@Zlength Int) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values)) (PreH14 : (((@Zlength Int) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  ((-1) <= (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))))

noncomputable def solver_entail_wit_14_1_split_goal_3 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : (((@Zlength Int) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : (((@Zlength Int) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values)) (PreH14 : (((@Zlength Int) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1) (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))))

noncomputable def solver_entail_wit_14_2 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : (((@Zlength Int) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : (((@Zlength Int) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values)) (PreH14 : (((@Zlength Int) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values_2 : (List Int), EX suf_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (((@Zlength Int) (pre_values_2)) = n) ” &&
  “ (PrefixCosts values inc_values_2 pre_values_2) ” &&
  “ (((@Zlength Int) (suf_values_2)) = n) ” &&
  “ (SuffixCosts values dec_values_2 suf_values_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (BestPeakPrefix values inc_values_2 dec_values_2 pre_values_2 suf_values_2 (i + 1) (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))) ” &&
  “ ((-1) <= (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))) ” &&
  “ ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values_2 (0 : Int)))) ∧ ((Znth k pre_values_2 (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values_2 (0 : Int)))) ∧ ((Znth k suf_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values_2)
  ** (int64Array.full dec n dec_values_2)
  ** (int64Array.full pre n pre_values_2)
  ** (int64Array.full suf n suf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : (((@Zlength Int) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : (((@Zlength Int) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values)) (PreH14 : (((@Zlength Int) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  TT && emp 
|--
  “ ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) <= 200020000000000) ” &&
  “ ((-1) <= (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1) (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_2_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : (((@Zlength Int) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : (((@Zlength Int) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values)) (PreH14 : (((@Zlength Int) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) <= 200020000000000)

noncomputable def solver_entail_wit_14_2_split_goal_2 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : (((@Zlength Int) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : (((@Zlength Int) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values)) (PreH14 : (((@Zlength Int) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  ((-1) <= (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))))

noncomputable def solver_entail_wit_14_2_split_goal_3 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (best < (0 : Int))) (PreH2 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : (((@Zlength Int) (inc_values)) = n)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : (((@Zlength Int) (dec_values)) = n)) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : (((@Zlength Int) (pre_values)) = n)) (PreH13 : (PrefixCosts values inc_values pre_values)) (PreH14 : (((@Zlength Int) (suf_values)) = n)) (PreH15 : (SuffixCosts values dec_values suf_values)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH19 : ((-1) <= best)) (PreH20 : (best <= 200020000000000)) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1) (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))))

noncomputable def solver_entail_wit_14_3 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values_2 : (List Int), EX suf_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (((@Zlength Int) (pre_values_2)) = n) ” &&
  “ (PrefixCosts values inc_values_2 pre_values_2) ” &&
  “ (((@Zlength Int) (suf_values_2)) = n) ” &&
  “ (SuffixCosts values dec_values_2 suf_values_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (BestPeakPrefix values inc_values_2 dec_values_2 pre_values_2 suf_values_2 (i + 1) (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))) ” &&
  “ ((-1) <= (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))) ” &&
  “ ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values_2 (0 : Int)))) ∧ ((Znth k pre_values_2 (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values_2 (0 : Int)))) ∧ ((Znth k suf_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values_2)
  ** (int64Array.full dec n dec_values_2)
  ** (int64Array.full pre n pre_values_2)
  ** (int64Array.full suf n suf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  TT && emp 
|--
  “ ((-1) <= (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1) (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_3_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  ((-1) <= (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))))

noncomputable def solver_entail_wit_14_3_split_goal_2 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1) (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))))

noncomputable def solver_entail_wit_14_4 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values_2 : (List Int), EX suf_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (((@Zlength Int) (pre_values_2)) = n) ” &&
  “ (PrefixCosts values inc_values_2 pre_values_2) ” &&
  “ (((@Zlength Int) (suf_values_2)) = n) ” &&
  “ (SuffixCosts values dec_values_2 suf_values_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (BestPeakPrefix values inc_values_2 dec_values_2 pre_values_2 suf_values_2 (i + 1) (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))) ” &&
  “ ((-1) <= (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))) ” &&
  “ ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values_2 (0 : Int)))) ∧ ((Znth k pre_values_2 (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values_2 (0 : Int)))) ∧ ((Znth k suf_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values_2)
  ** (int64Array.full dec n dec_values_2)
  ** (int64Array.full pre n pre_values_2)
  ** (int64Array.full suf n suf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  TT && emp 
|--
  “ ((-1) <= (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1) (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_4_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  ((-1) <= (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))))

noncomputable def solver_entail_wit_14_4_split_goal_2 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) < best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1) (((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))))

noncomputable def solver_entail_wit_14_5 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values_2 : (List Int), EX suf_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (((@Zlength Int) (pre_values_2)) = n) ” &&
  “ (PrefixCosts values inc_values_2 pre_values_2) ” &&
  “ (((@Zlength Int) (suf_values_2)) = n) ” &&
  “ (SuffixCosts values dec_values_2 suf_values_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (BestPeakPrefix values inc_values_2 dec_values_2 pre_values_2 suf_values_2 (i + 1) best) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values_2 (0 : Int)))) ∧ ((Znth k pre_values_2 (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values_2 (0 : Int)))) ∧ ((Znth k suf_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values_2)
  ** (int64Array.full dec n dec_values_2)
  ** (int64Array.full pre n pre_values_2)
  ** (int64Array.full suf n suf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  TT && emp 
|--
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1) best) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_5_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1) best)

noncomputable def solver_entail_wit_14_6 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
|--
  EX inc_values_2 : (List Int), EX dec_values_2 : (List Int), EX pre_values_2 : (List Int), EX suf_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values_2)) = n) ” &&
  “ (LeftProfilePrefix values inc_values_2) ” &&
  “ (((@Zlength Int) (dec_values_2)) = n) ” &&
  “ (RightProfileSuffix values dec_values_2) ” &&
  “ (((@Zlength Int) (pre_values_2)) = n) ” &&
  “ (PrefixCosts values inc_values_2 pre_values_2) ” &&
  “ (((@Zlength Int) (suf_values_2)) = n) ” &&
  “ (SuffixCosts values dec_values_2 suf_values_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (BestPeakPrefix values inc_values_2 dec_values_2 pre_values_2 suf_values_2 (i + 1) best) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values_2 (0 : Int))) ∧ ((Znth k inc_values_2 (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values_2 (0 : Int)))) ∧ ((Znth k dec_values_2 (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values_2 (0 : Int)))) ∧ ((Znth k pre_values_2 (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values_2 (0 : Int)))) ∧ ((Znth k suf_values_2 (0 : Int)) <= 100010000000000))) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values_2)
  ** (int64Array.full dec n dec_values_2)
  ** (int64Array.full pre n pre_values_2)
  ** (int64Array.full suf n suf_values_2)
) ∨
(
forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  TT && emp 
|--
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1) best) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_6_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((((((Znth i pre_values (0 : Int)) + (Znth i suf_values (0 : Int))) - ((Znth i inc_values (0 : Int)) - (Znth i values (0 : Int)))) - ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) + ((Znth i dec_values (0 : Int)) - (Znth i values (0 : Int)))) >= best)) (PreH2 : (best >= (0 : Int))) (PreH3 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : (((@Zlength Int) (inc_values)) = n)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : (((@Zlength Int) (dec_values)) = n)) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : (((@Zlength Int) (pre_values)) = n)) (PreH14 : (PrefixCosts values inc_values pre_values)) (PreH15 : (((@Zlength Int) (suf_values)) = n)) (PreH16 : (SuffixCosts values dec_values suf_values)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i <= n)) (PreH19 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH20 : ((-1) <= best)) (PreH21 : (best <= 200020000000000)) (PreH22 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (BestPeakPrefix values inc_values dec_values pre_values suf_values (i + 1) best)

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (((@Zlength Int) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values)) (PreH12 : (((@Zlength Int) (suf_values)) = n)) (PreH13 : (SuffixCosts values dec_values suf_values)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH17 : ((-1) <= best)) (PreH18 : (best <= 200020000000000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full suf n suf_values)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_lib.Spec  values best) ”
  &&  (int64Array.full a n values)
  ** (int64Array.full_shape inc n)
  ** (int64Array.full_shape dec n)
  ** (int64Array.full_shape pre n)
  ** (int64Array.full_shape suf n)
) ∨
(
forall (values : (List Int)) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (((@Zlength Int) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values)) (PreH12 : (((@Zlength Int) (suf_values)) = n)) (PreH13 : (SuffixCosts values dec_values suf_values)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH17 : ((-1) <= best)) (PreH18 : (best <= 200020000000000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full suf n suf_values)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_lib.Spec  values best) ”
  &&  (int64Array.full_shape inc n)
  ** (int64Array.full_shape dec n)
  ** (int64Array.full_shape pre n)
  ** (int64Array.full_shape suf n)
)

noncomputable def solver_return_wit_1_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (((@Zlength Int) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values)) (PreH12 : (((@Zlength Int) (suf_values)) = n)) (PreH13 : (SuffixCosts values dec_values suf_values)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH17 : ((-1) <= best)) (PreH18 : (best <= 200020000000000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full suf n suf_values)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_lib.Spec  values best) ”

noncomputable def solver_return_wit_1_split_goal_spatial : Prop :=
  forall (values : (List Int)) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (((@Zlength Int) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values)) (PreH12 : (((@Zlength Int) (suf_values)) = n)) (PreH13 : (SuffixCosts values dec_values suf_values)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH17 : ((-1) <= best)) (PreH18 : (best <= 200020000000000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full suf n suf_values)
|--
  (int64Array.full_shape inc n)
  ** (int64Array.full_shape dec n)
  ** (int64Array.full_shape pre n)
  ** (int64Array.full_shape suf n)

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  (int64Array.full a n values)
  ** (int64Array.undef_full inc n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ”
  &&  (((a + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** (int64Array.missing_i a (0 : Int) (0 : Int) n values)
  ** (int64Array.undef_full inc n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  (int64Array.full a n values)
  ** (int64Array.undef_full inc n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ”
  &&  (((inc + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg inc 1 n)
  ** (int64Array.full a n values)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_3 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (inc_values)) = i)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.full a n values)
  ** (int64Array.seg inc (0 : Int) i inc_values)
  ** (int64Array.undef_seg inc i n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (inc_values)) = i) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)
  ** (int64Array.seg inc (0 : Int) i inc_values)
  ** (int64Array.undef_seg inc i n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_4 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Int) (inc_values)) = i)) (PreH9 : (LeftProfilePrefix values inc_values)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.full a n values)
  ** (int64Array.seg inc (0 : Int) i inc_values)
  ** (int64Array.undef_seg inc i n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (inc_values)) = i) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ”
  &&  (((inc + ((i - 1) * sizeof(INT64)))) # Int64 |-> ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int))))
  ** (int64Array.missing_i inc (i - 1) (0 : Int) i inc_values)
  ** (int64Array.full a n values)
  ** (int64Array.undef_seg inc i n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_5 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg inc (0 : Int) i inc_values)
  ** (int64Array.full a n values)
  ** (int64Array.undef_seg inc i n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((Znth i values (0 : Int)) > ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1)) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (inc_values)) = i) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)
  ** (int64Array.seg inc (0 : Int) i inc_values)
  ** (int64Array.undef_seg inc i n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_6 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg inc (0 : Int) i inc_values)
  ** (int64Array.full a n values)
  ** (int64Array.undef_seg inc i n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((Znth i values (0 : Int)) <= ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1)) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (inc_values)) = i) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ”
  &&  (((inc + ((i - 1) * sizeof(INT64)))) # Int64 |-> ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int))))
  ** (int64Array.missing_i inc (i - 1) (0 : Int) i inc_values)
  ** (int64Array.full a n values)
  ** (int64Array.undef_seg inc i n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_7 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.full a n values)
  ** (int64Array.seg inc (0 : Int) i inc_values)
  ** (int64Array.undef_seg inc i n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((Znth i values (0 : Int)) > ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1)) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (inc_values)) = i) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ”
  &&  (((inc + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg inc (i + 1) n)
  ** (int64Array.full a n values)
  ** (int64Array.seg inc (0 : Int) i inc_values)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_8 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Int) (inc_values)) = i)) (PreH10 : (LeftProfilePrefix values inc_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg inc (0 : Int) i inc_values)
  ** (int64Array.full a n values)
  ** (int64Array.undef_seg inc i n)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((Znth i values (0 : Int)) <= ((Znth ((i - 1) - (0 : Int)) inc_values (0 : Int)) + 1)) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (inc_values)) = i) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ”
  &&  (((inc + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg inc (i + 1) n)
  ** (int64Array.seg inc (0 : Int) i inc_values)
  ** (int64Array.full a n values)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_9 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ”
  &&  (((a + ((n - 1) * sizeof(INT64)))) # Int64 |-> ((Znth (n - 1) values (0 : Int))))
  ** (int64Array.missing_i a (n - 1) (0 : Int) n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_10 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_full dec n)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ”
  &&  (((dec + ((n - 1) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_missing_i dec (n - 1) (0 : Int) n)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_11 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2))) (PreH10 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_seg dec (0 : Int) (i + 1))
  ** (int64Array.seg dec (i + 1) n dec_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (i >= (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ ((-1) <= i) ” &&
  “ (i <= (n - 2)) ” &&
  “ (((@Zlength Int) (dec_values)) = ((n - i) - 1)) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_seg dec (0 : Int) (i + 1))
  ** (int64Array.seg dec (i + 1) n dec_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_12 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : ((-1) <= i)) (PreH9 : (i <= (n - 2))) (PreH10 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH11 : (RightProfileSuffix values dec_values)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_seg dec (0 : Int) (i + 1))
  ** (int64Array.seg dec (i + 1) n dec_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (i >= (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ ((-1) <= i) ” &&
  “ (i <= (n - 2)) ” &&
  “ (((@Zlength Int) (dec_values)) = ((n - i) - 1)) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000))) ”
  &&  (((dec + ((i + 1) * sizeof(INT64)))) # Int64 |-> ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int))))
  ** (int64Array.missing_i dec (i + 1) (i + 1) n dec_values)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_seg dec (0 : Int) (i + 1))
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_13 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg dec (i + 1) n dec_values)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_seg dec (0 : Int) (i + 1))
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((Znth i values (0 : Int)) > ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1)) ” &&
  “ (i >= (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ ((-1) <= i) ” &&
  “ (i <= (n - 2)) ” &&
  “ (((@Zlength Int) (dec_values)) = ((n - i) - 1)) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)
  ** (int64Array.seg dec (i + 1) n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_seg dec (0 : Int) (i + 1))
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_14 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg dec (i + 1) n dec_values)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_seg dec (0 : Int) (i + 1))
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((Znth i values (0 : Int)) <= ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1)) ” &&
  “ (i >= (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ ((-1) <= i) ” &&
  “ (i <= (n - 2)) ” &&
  “ (((@Zlength Int) (dec_values)) = ((n - i) - 1)) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000))) ”
  &&  (((dec + ((i + 1) * sizeof(INT64)))) # Int64 |-> ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int))))
  ** (int64Array.missing_i dec (i + 1) (i + 1) n dec_values)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_seg dec (0 : Int) (i + 1))
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_15 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.full a n values)
  ** (int64Array.seg dec (i + 1) n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_seg dec (0 : Int) (i + 1))
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((Znth i values (0 : Int)) > ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1)) ” &&
  “ (i >= (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ ((-1) <= i) ” &&
  “ (i <= (n - 2)) ” &&
  “ (((@Zlength Int) (dec_values)) = ((n - i) - 1)) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000))) ”
  &&  (((dec + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_missing_i dec i (0 : Int) (i + 1))
  ** (int64Array.full a n values)
  ** (int64Array.seg dec (i + 1) n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_16 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : ((-1) <= i)) (PreH10 : (i <= (n - 2))) (PreH11 : (((@Zlength Int) (dec_values)) = ((n - i) - 1))) (PreH12 : (RightProfileSuffix values dec_values)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.seg dec (i + 1) n dec_values)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_seg dec (0 : Int) (i + 1))
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ ((Znth i values (0 : Int)) <= ((Znth ((i + 1) - (i + 1)) dec_values (0 : Int)) + 1)) ” &&
  “ (i >= (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ ((-1) <= i) ” &&
  “ (i <= (n - 2)) ” &&
  “ (((@Zlength Int) (dec_values)) = ((n - i) - 1)) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (dec_values)))) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000))) ”
  &&  (((dec + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_missing_i dec i (0 : Int) (i + 1))
  ** (int64Array.seg dec (i + 1) n dec_values)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_17 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000))) ”
  &&  (((inc + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) inc_values (0 : Int))))
  ** (int64Array.missing_i inc (0 : Int) (0 : Int) n inc_values)
  ** (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_18 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.full inc n inc_values)
  ** (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000))) ”
  &&  (((a + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) values (0 : Int))))
  ** (int64Array.missing_i a (0 : Int) (0 : Int) n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_19 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.undef_full pre n)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k dec_values (0 : Int))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000))) ”
  &&  (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg pre 1 n)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_20 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.seg pre (0 : Int) i pre_values)
  ** (int64Array.undef_seg pre i n)
  ** (int64Array.undef_full suf n)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = i) ” &&
  “ (PartialPrefixCosts values inc_values pre_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000))) ”
  &&  (((pre + ((i - 1) * sizeof(INT64)))) # Int64 |-> ((Znth ((i - 1) - (0 : Int)) pre_values (0 : Int))))
  ** (int64Array.missing_i pre (i - 1) (0 : Int) i pre_values)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.undef_seg pre i n)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_21 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.seg pre (0 : Int) i pre_values)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.undef_seg pre i n)
  ** (int64Array.undef_full suf n)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = i) ” &&
  “ (PartialPrefixCosts values inc_values pre_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000))) ”
  &&  (((inc + (i * sizeof(INT64)))) # Int64 |-> ((Znth i inc_values (0 : Int))))
  ** (int64Array.missing_i inc i (0 : Int) n inc_values)
  ** (int64Array.seg pre (0 : Int) i pre_values)
  ** (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.undef_seg pre i n)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_22 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full inc n inc_values)
  ** (int64Array.seg pre (0 : Int) i pre_values)
  ** (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.undef_seg pre i n)
  ** (int64Array.undef_full suf n)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = i) ” &&
  “ (PartialPrefixCosts values inc_values pre_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.seg pre (0 : Int) i pre_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.undef_seg pre i n)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_23 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Int) (pre_values)) = i)) (PreH13 : (PartialPrefixCosts values inc_values pre_values)) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.seg pre (0 : Int) i pre_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.undef_seg pre i n)
  ** (int64Array.undef_full suf n)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) (pre_values)) = i) ” &&
  “ (PartialPrefixCosts values inc_values pre_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((0 : Int) <= (Znth k pre_values (0 : Int))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000))) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg pre (i + 1) n)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.seg pre (0 : Int) i pre_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_24 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : (((@Zlength Int) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000))) ”
  &&  (((dec + ((n - 1) * sizeof(INT64)))) # Int64 |-> ((Znth (n - 1) dec_values (0 : Int))))
  ** (int64Array.missing_i dec (n - 1) (0 : Int) n dec_values)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_25 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : (((@Zlength Int) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full dec n dec_values)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000))) ”
  &&  (((a + ((n - 1) * sizeof(INT64)))) # Int64 |-> ((Znth (n - 1) values (0 : Int))))
  ** (int64Array.missing_i a (n - 1) (0 : Int) n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_full suf n)

noncomputable def solver_partial_solve_wit_26 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (((@Zlength Int) (inc_values)) = n)) (PreH6 : (LeftProfilePrefix values inc_values)) (PreH7 : (((@Zlength Int) (dec_values)) = n)) (PreH8 : (RightProfileSuffix values dec_values)) (PreH9 : (((@Zlength Int) (pre_values)) = n)) (PreH10 : (PrefixCosts values inc_values pre_values)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_full suf n)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000))) ”
  &&  (((suf + ((n - 1) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_missing_i suf (n - 1) (0 : Int) n)
  ** (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full pre n pre_values)

noncomputable def solver_partial_solve_wit_27 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (((@Zlength Int) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values)) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2))) (PreH14 : (((@Zlength Int) (suf_values)) = ((n - i) - 1))) (PreH15 : (PartialSuffixCosts values dec_values suf_values)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_seg suf (0 : Int) (i + 1))
  ** (int64Array.seg suf (i + 1) n suf_values)
|--
  “ (i >= (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ ((-1) <= i) ” &&
  “ (i <= (n - 2)) ” &&
  “ (((@Zlength Int) (suf_values)) = ((n - i) - 1)) ” &&
  “ (PartialSuffixCosts values dec_values suf_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (((suf + ((i + 1) * sizeof(INT64)))) # Int64 |-> ((Znth ((i + 1) - (i + 1)) suf_values (0 : Int))))
  ** (int64Array.missing_i suf (i + 1) (i + 1) n suf_values)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_seg suf (0 : Int) (i + 1))

noncomputable def solver_partial_solve_wit_28 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (((@Zlength Int) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values)) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2))) (PreH14 : (((@Zlength Int) (suf_values)) = ((n - i) - 1))) (PreH15 : (PartialSuffixCosts values dec_values suf_values)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.seg suf (i + 1) n suf_values)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_seg suf (0 : Int) (i + 1))
|--
  “ (i >= (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ ((-1) <= i) ” &&
  “ (i <= (n - 2)) ” &&
  “ (((@Zlength Int) (suf_values)) = ((n - i) - 1)) ” &&
  “ (PartialSuffixCosts values dec_values suf_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (((dec + (i * sizeof(INT64)))) # Int64 |-> ((Znth i dec_values (0 : Int))))
  ** (int64Array.missing_i dec i (0 : Int) n dec_values)
  ** (int64Array.seg suf (i + 1) n suf_values)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_seg suf (0 : Int) (i + 1))

noncomputable def solver_partial_solve_wit_29 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (((@Zlength Int) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values)) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2))) (PreH14 : (((@Zlength Int) (suf_values)) = ((n - i) - 1))) (PreH15 : (PartialSuffixCosts values dec_values suf_values)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full dec n dec_values)
  ** (int64Array.seg suf (i + 1) n suf_values)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_seg suf (0 : Int) (i + 1))
|--
  “ (i >= (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ ((-1) <= i) ” &&
  “ (i <= (n - 2)) ” &&
  “ (((@Zlength Int) (suf_values)) = ((n - i) - 1)) ” &&
  “ (PartialSuffixCosts values dec_values suf_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.seg suf (i + 1) n suf_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_seg suf (0 : Int) (i + 1))

noncomputable def solver_partial_solve_wit_30 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (((@Zlength Int) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values)) (PreH12 : ((-1) <= i)) (PreH13 : (i <= (n - 2))) (PreH14 : (((@Zlength Int) (suf_values)) = ((n - i) - 1))) (PreH15 : (PartialSuffixCosts values dec_values suf_values)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.seg suf (i + 1) n suf_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.undef_seg suf (0 : Int) (i + 1))
|--
  “ (i >= (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ ((-1) <= i) ” &&
  “ (i <= (n - 2)) ” &&
  “ (((@Zlength Int) (suf_values)) = ((n - i) - 1)) ” &&
  “ (PartialSuffixCosts values dec_values suf_values) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (suf_values)))) -> (((0 : Int) <= (Znth k suf_values (0 : Int))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (((suf + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_missing_i suf i (0 : Int) (i + 1))
  ** (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.seg suf (i + 1) n suf_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full pre n pre_values)

noncomputable def solver_partial_solve_wit_31 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (((@Zlength Int) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values)) (PreH12 : (((@Zlength Int) (suf_values)) = n)) (PreH13 : (SuffixCosts values dec_values suf_values)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH17 : ((-1) <= best)) (PreH18 : (best <= 200020000000000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full suf n suf_values)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ (((@Zlength Int) (suf_values)) = n) ” &&
  “ (SuffixCosts values dec_values suf_values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (((inc + (i * sizeof(INT64)))) # Int64 |-> ((Znth i inc_values (0 : Int))))
  ** (int64Array.missing_i inc i (0 : Int) n inc_values)
  ** (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full suf n suf_values)

noncomputable def solver_partial_solve_wit_32 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (((@Zlength Int) (inc_values)) = n)) (PreH7 : (LeftProfilePrefix values inc_values)) (PreH8 : (((@Zlength Int) (dec_values)) = n)) (PreH9 : (RightProfileSuffix values dec_values)) (PreH10 : (((@Zlength Int) (pre_values)) = n)) (PreH11 : (PrefixCosts values inc_values pre_values)) (PreH12 : (((@Zlength Int) (suf_values)) = n)) (PreH13 : (SuffixCosts values dec_values suf_values)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH17 : ((-1) <= best)) (PreH18 : (best <= 200020000000000)) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full inc n inc_values)
  ** (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full suf n suf_values)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ (((@Zlength Int) (suf_values)) = n) ” &&
  “ (SuffixCosts values dec_values suf_values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (((dec + (i * sizeof(INT64)))) # Int64 |-> ((Znth i dec_values (0 : Int))))
  ** (int64Array.missing_i dec i (0 : Int) n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full a n values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full suf n suf_values)

noncomputable def solver_partial_solve_wit_33 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full a n values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full suf n suf_values)
|--
  “ ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ (((@Zlength Int) (suf_values)) = n) ” &&
  “ (SuffixCosts values dec_values suf_values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (((inc + (i * sizeof(INT64)))) # Int64 |-> ((Znth i inc_values (0 : Int))))
  ** (int64Array.missing_i inc i (0 : Int) n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full a n values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full suf n suf_values)

noncomputable def solver_partial_solve_wit_34 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full a n values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full suf n suf_values)
|--
  “ ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ (((@Zlength Int) (suf_values)) = n) ” &&
  “ (SuffixCosts values dec_values suf_values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (((dec + (i * sizeof(INT64)))) # Int64 |-> ((Znth i dec_values (0 : Int))))
  ** (int64Array.missing_i dec i (0 : Int) n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full a n values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full suf n suf_values)

noncomputable def solver_partial_solve_wit_35 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full a n values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full suf n suf_values)
|--
  “ ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ (((@Zlength Int) (suf_values)) = n) ” &&
  “ (SuffixCosts values dec_values suf_values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64 |-> ((Znth i pre_values (0 : Int))))
  ** (int64Array.missing_i pre i (0 : Int) n pre_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full a n values)
  ** (int64Array.full suf n suf_values)

noncomputable def solver_partial_solve_wit_36 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full pre n pre_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full a n values)
  ** (int64Array.full suf n suf_values)
|--
  “ ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ (((@Zlength Int) (suf_values)) = n) ” &&
  “ (SuffixCosts values dec_values suf_values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (((suf + (i * sizeof(INT64)))) # Int64 |-> ((Znth i suf_values (0 : Int))))
  ** (int64Array.missing_i suf i (0 : Int) n suf_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full a n values)

noncomputable def solver_partial_solve_wit_37 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full a n values)
|--
  “ ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ (((@Zlength Int) (suf_values)) = n) ” &&
  “ (SuffixCosts values dec_values suf_values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (((inc + (i * sizeof(INT64)))) # Int64 |-> ((Znth i inc_values (0 : Int))))
  ** (int64Array.missing_i inc i (0 : Int) n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full a n values)

noncomputable def solver_partial_solve_wit_38 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full a n values)
|--
  “ ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ (((@Zlength Int) (suf_values)) = n) ” &&
  “ (SuffixCosts values dec_values suf_values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full dec n dec_values)

noncomputable def solver_partial_solve_wit_39 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full dec n dec_values)
|--
  “ ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ (((@Zlength Int) (suf_values)) = n) ” &&
  “ (SuffixCosts values dec_values suf_values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (((dec + (i * sizeof(INT64)))) # Int64 |-> ((Znth i dec_values (0 : Int))))
  ** (int64Array.missing_i dec i (0 : Int) n dec_values)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)

noncomputable def solver_partial_solve_wit_40 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full dec n dec_values)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
|--
  “ ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ (((@Zlength Int) (suf_values)) = n) ” &&
  “ (SuffixCosts values dec_values suf_values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)

noncomputable def solver_partial_solve_wit_41 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
|--
  “ ((Znth i inc_values (0 : Int)) > (Znth i dec_values (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ (((@Zlength Int) (suf_values)) = n) ” &&
  “ (SuffixCosts values dec_values suf_values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)

noncomputable def solver_partial_solve_wit_42 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full a n values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full suf n suf_values)
|--
  “ ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ (((@Zlength Int) (suf_values)) = n) ” &&
  “ (SuffixCosts values dec_values suf_values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64 |-> ((Znth i pre_values (0 : Int))))
  ** (int64Array.missing_i pre i (0 : Int) n pre_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full a n values)
  ** (int64Array.full suf n suf_values)

noncomputable def solver_partial_solve_wit_43 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full pre n pre_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full a n values)
  ** (int64Array.full suf n suf_values)
|--
  “ ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ (((@Zlength Int) (suf_values)) = n) ” &&
  “ (SuffixCosts values dec_values suf_values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (((suf + (i * sizeof(INT64)))) # Int64 |-> ((Znth i suf_values (0 : Int))))
  ** (int64Array.missing_i suf i (0 : Int) n suf_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full a n values)

noncomputable def solver_partial_solve_wit_44 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full a n values)
|--
  “ ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ (((@Zlength Int) (suf_values)) = n) ” &&
  “ (SuffixCosts values dec_values suf_values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (((inc + (i * sizeof(INT64)))) # Int64 |-> ((Znth i inc_values (0 : Int))))
  ** (int64Array.missing_i inc i (0 : Int) n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full a n values)

noncomputable def solver_partial_solve_wit_45 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full a n values)
|--
  “ ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ (((@Zlength Int) (suf_values)) = n) ” &&
  “ (SuffixCosts values dec_values suf_values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full dec n dec_values)

noncomputable def solver_partial_solve_wit_46 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
  ** (int64Array.full dec n dec_values)
|--
  “ ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ (((@Zlength Int) (suf_values)) = n) ” &&
  “ (SuffixCosts values dec_values suf_values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (((dec + (i * sizeof(INT64)))) # Int64 |-> ((Znth i dec_values (0 : Int))))
  ** (int64Array.missing_i dec i (0 : Int) n dec_values)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)

noncomputable def solver_partial_solve_wit_47 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full dec n dec_values)
  ** (int64Array.full a n values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
|--
  “ ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ (((@Zlength Int) (suf_values)) = n) ” &&
  “ (SuffixCosts values dec_values suf_values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)

noncomputable def solver_partial_solve_wit_48 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (inc : Int) (dec : Int) (pre : Int) (suf : Int) (inc_values : (List Int)) (dec_values : (List Int)) (pre_values : (List Int)) (suf_values : (List Int)) (i : Int) (best : Int) ,
forall (PreH1 : ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (((@Zlength Int) (inc_values)) = n)) (PreH8 : (LeftProfilePrefix values inc_values)) (PreH9 : (((@Zlength Int) (dec_values)) = n)) (PreH10 : (RightProfileSuffix values dec_values)) (PreH11 : (((@Zlength Int) (pre_values)) = n)) (PreH12 : (PrefixCosts values inc_values pre_values)) (PreH13 : (((@Zlength Int) (suf_values)) = n)) (PreH14 : (SuffixCosts values dec_values suf_values)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= n)) (PreH17 : (BestPeakPrefix values inc_values dec_values pre_values suf_values i best)) (PreH18 : ((-1) <= best)) (PreH19 : (best <= 200020000000000)) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000)))) ,
  (int64Array.full a n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)
|--
  “ ((Znth i inc_values (0 : Int)) <= (Znth i dec_values (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (inc_values)) = n) ” &&
  “ (LeftProfilePrefix values inc_values) ” &&
  “ (((@Zlength Int) (dec_values)) = n) ” &&
  “ (RightProfileSuffix values dec_values) ” &&
  “ (((@Zlength Int) (pre_values)) = n) ” &&
  “ (PrefixCosts values inc_values pre_values) ” &&
  “ (((@Zlength Int) (suf_values)) = n) ” &&
  “ (SuffixCosts values dec_values suf_values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (BestPeakPrefix values inc_values dec_values pre_values suf_values i best) ” &&
  “ ((-1) <= best) ” &&
  “ (best <= 200020000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((((((((1 <= (Znth k inc_values (0 : Int))) ∧ ((Znth k inc_values (0 : Int)) <= 1000100000)) ∧ (1 <= (Znth k dec_values (0 : Int)))) ∧ ((Znth k dec_values (0 : Int)) <= 1000100000)) ∧ ((0 : Int) <= (Znth k pre_values (0 : Int)))) ∧ ((Znth k pre_values (0 : Int)) <= 100010000000000)) ∧ ((0 : Int) <= (Znth k suf_values (0 : Int)))) ∧ ((Znth k suf_values (0 : Int)) <= 100010000000000))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)
  ** (int64Array.full dec n dec_values)
  ** (int64Array.full inc n inc_values)
  ** (int64Array.full suf n suf_values)
  ** (int64Array.full pre n pre_values)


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
  proof_of_solver_safety_wit_26 : solver_safety_wit_26
  proof_of_solver_safety_wit_27 : solver_safety_wit_27
  proof_of_solver_safety_wit_28 : solver_safety_wit_28
  proof_of_solver_safety_wit_29 : solver_safety_wit_29
  proof_of_solver_safety_wit_30 : solver_safety_wit_30
  proof_of_solver_safety_wit_31 : solver_safety_wit_31
  proof_of_solver_safety_wit_32 : solver_safety_wit_32
  proof_of_solver_safety_wit_33 : solver_safety_wit_33
  proof_of_solver_safety_wit_34 : solver_safety_wit_34
  proof_of_solver_safety_wit_35 : solver_safety_wit_35
  proof_of_solver_safety_wit_36 : solver_safety_wit_36
  proof_of_solver_safety_wit_37 : solver_safety_wit_37
  proof_of_solver_safety_wit_38 : solver_safety_wit_38
  proof_of_solver_safety_wit_39 : solver_safety_wit_39
  proof_of_solver_safety_wit_40 : solver_safety_wit_40
  proof_of_solver_safety_wit_41 : solver_safety_wit_41
  proof_of_solver_safety_wit_42 : solver_safety_wit_42
  proof_of_solver_safety_wit_43 : solver_safety_wit_43
  proof_of_solver_safety_wit_44 : solver_safety_wit_44
  proof_of_solver_safety_wit_45 : solver_safety_wit_45
  proof_of_solver_safety_wit_46 : solver_safety_wit_46
  proof_of_solver_safety_wit_47 : solver_safety_wit_47
  proof_of_solver_safety_wit_48 : solver_safety_wit_48
  proof_of_solver_safety_wit_49 : solver_safety_wit_49
  proof_of_solver_safety_wit_50 : solver_safety_wit_50
  proof_of_solver_safety_wit_51 : solver_safety_wit_51
  proof_of_solver_safety_wit_52 : solver_safety_wit_52
  proof_of_solver_safety_wit_53 : solver_safety_wit_53
  proof_of_solver_safety_wit_54 : solver_safety_wit_54
  proof_of_solver_safety_wit_55 : solver_safety_wit_55
  proof_of_solver_safety_wit_56 : solver_safety_wit_56
  proof_of_solver_safety_wit_57 : solver_safety_wit_57
  proof_of_solver_safety_wit_58 : solver_safety_wit_58
  proof_of_solver_safety_wit_59 : solver_safety_wit_59
  proof_of_solver_safety_wit_60 : solver_safety_wit_60
  proof_of_solver_safety_wit_61 : solver_safety_wit_61
  proof_of_solver_safety_wit_62 : solver_safety_wit_62
  proof_of_solver_safety_wit_63 : solver_safety_wit_63
  proof_of_solver_safety_wit_64 : solver_safety_wit_64
  proof_of_solver_safety_wit_65 : solver_safety_wit_65
  proof_of_solver_safety_wit_66 : solver_safety_wit_66
  proof_of_solver_safety_wit_67 : solver_safety_wit_67
  proof_of_solver_safety_wit_68 : solver_safety_wit_68
  proof_of_solver_safety_wit_69 : solver_safety_wit_69
  proof_of_solver_safety_wit_70 : solver_safety_wit_70
  proof_of_solver_safety_wit_71 : solver_safety_wit_71
  proof_of_solver_safety_wit_72 : solver_safety_wit_72
  proof_of_solver_safety_wit_73 : solver_safety_wit_73
  proof_of_solver_safety_wit_74 : solver_safety_wit_74
  proof_of_solver_safety_wit_75 : solver_safety_wit_75
  proof_of_solver_safety_wit_76 : solver_safety_wit_76
  proof_of_solver_safety_wit_77 : solver_safety_wit_77
  proof_of_solver_safety_wit_78 : solver_safety_wit_78
  proof_of_solver_safety_wit_79 : solver_safety_wit_79
  proof_of_solver_safety_wit_80 : solver_safety_wit_80
  proof_of_solver_safety_wit_81 : solver_safety_wit_81
  proof_of_solver_safety_wit_82 : solver_safety_wit_82
  proof_of_solver_safety_wit_83 : solver_safety_wit_83
  proof_of_solver_safety_wit_84 : solver_safety_wit_84
  proof_of_solver_safety_wit_85 : solver_safety_wit_85
  proof_of_solver_safety_wit_86 : solver_safety_wit_86
  proof_of_solver_safety_wit_87 : solver_safety_wit_87
  proof_of_solver_safety_wit_88 : solver_safety_wit_88
  proof_of_solver_safety_wit_89 : solver_safety_wit_89
  proof_of_solver_safety_wit_90 : solver_safety_wit_90
  proof_of_solver_safety_wit_91 : solver_safety_wit_91
  proof_of_solver_safety_wit_92 : solver_safety_wit_92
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
  proof_of_solver_partial_solve_wit_16 : solver_partial_solve_wit_16
  proof_of_solver_partial_solve_wit_17 : solver_partial_solve_wit_17
  proof_of_solver_partial_solve_wit_18 : solver_partial_solve_wit_18
  proof_of_solver_partial_solve_wit_19 : solver_partial_solve_wit_19
  proof_of_solver_partial_solve_wit_20 : solver_partial_solve_wit_20
  proof_of_solver_partial_solve_wit_21 : solver_partial_solve_wit_21
  proof_of_solver_partial_solve_wit_22 : solver_partial_solve_wit_22
  proof_of_solver_partial_solve_wit_23 : solver_partial_solve_wit_23
  proof_of_solver_partial_solve_wit_24 : solver_partial_solve_wit_24
  proof_of_solver_partial_solve_wit_25 : solver_partial_solve_wit_25
  proof_of_solver_partial_solve_wit_26 : solver_partial_solve_wit_26
  proof_of_solver_partial_solve_wit_27 : solver_partial_solve_wit_27
  proof_of_solver_partial_solve_wit_28 : solver_partial_solve_wit_28
  proof_of_solver_partial_solve_wit_29 : solver_partial_solve_wit_29
  proof_of_solver_partial_solve_wit_30 : solver_partial_solve_wit_30
  proof_of_solver_partial_solve_wit_31 : solver_partial_solve_wit_31
  proof_of_solver_partial_solve_wit_32 : solver_partial_solve_wit_32
  proof_of_solver_partial_solve_wit_33 : solver_partial_solve_wit_33
  proof_of_solver_partial_solve_wit_34 : solver_partial_solve_wit_34
  proof_of_solver_partial_solve_wit_35 : solver_partial_solve_wit_35
  proof_of_solver_partial_solve_wit_36 : solver_partial_solve_wit_36
  proof_of_solver_partial_solve_wit_37 : solver_partial_solve_wit_37
  proof_of_solver_partial_solve_wit_38 : solver_partial_solve_wit_38
  proof_of_solver_partial_solve_wit_39 : solver_partial_solve_wit_39
  proof_of_solver_partial_solve_wit_40 : solver_partial_solve_wit_40
  proof_of_solver_partial_solve_wit_41 : solver_partial_solve_wit_41
  proof_of_solver_partial_solve_wit_42 : solver_partial_solve_wit_42
  proof_of_solver_partial_solve_wit_43 : solver_partial_solve_wit_43
  proof_of_solver_partial_solve_wit_44 : solver_partial_solve_wit_44
  proof_of_solver_partial_solve_wit_45 : solver_partial_solve_wit_45
  proof_of_solver_partial_solve_wit_46 : solver_partial_solve_wit_46
  proof_of_solver_partial_solve_wit_47 : solver_partial_solve_wit_47
  proof_of_solver_partial_solve_wit_48 : solver_partial_solve_wit_48
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2
  proof_of_solver_entail_wit_3 : solver_entail_wit_3
  proof_of_solver_entail_wit_4 : solver_entail_wit_4
  proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1
  proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2
  proof_of_solver_entail_wit_6 : solver_entail_wit_6
  proof_of_solver_entail_wit_7 : solver_entail_wit_7
  proof_of_solver_entail_wit_8 : solver_entail_wit_8
  proof_of_solver_entail_wit_9 : solver_entail_wit_9
  proof_of_solver_entail_wit_10 : solver_entail_wit_10
  proof_of_solver_entail_wit_11 : solver_entail_wit_11
  proof_of_solver_entail_wit_12 : solver_entail_wit_12
  proof_of_solver_entail_wit_13 : solver_entail_wit_13
  proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1
  proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2
  proof_of_solver_entail_wit_14_3 : solver_entail_wit_14_3
  proof_of_solver_entail_wit_14_4 : solver_entail_wit_14_4
  proof_of_solver_entail_wit_14_5 : solver_entail_wit_14_5
  proof_of_solver_entail_wit_14_6 : solver_entail_wit_14_6
  proof_of_solver_return_wit_1 : solver_return_wit_1

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_goal
