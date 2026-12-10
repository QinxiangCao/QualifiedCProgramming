import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib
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
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  “ ((2 * h) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * h)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (d < h)) (PreH2 : (d <= (2 * h))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= h)) (PreH6 : (h <= d)) (PreH7 : (d <= (n - 1))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  “ False ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (d >= h)) (PreH2 : (d <= (2 * h))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= h)) (PreH6 : (h <= d)) (PreH7 : (d <= (n - 1))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (d = 1)) (PreH2 : (d >= h)) (PreH3 : (d <= (2 * h))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= h)) (PreH7 : (h <= d)) (PreH8 : (d <= (n - 1))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n > 2)) (PreH2 : (d = 1)) (PreH3 : (d >= h)) (PreH4 : (d <= (2 * h))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= h)) (PreH8 : (h <= d)) (PreH9 : (d <= (n - 1))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (d > (2 * h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (d > (2 * h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n > 2)) (PreH2 : (d = 1)) (PreH3 : (d >= h)) (PreH4 : (d <= (2 * h))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= h)) (PreH8 : (h <= d)) (PreH9 : (d <= (n - 1))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1))) (PreH6 : (Feasible n d h)) ,
  ((( &( "count" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1))) (PreH6 : (Feasible n d h)) ,
  ((( &( "next" ) )) # Int |->_)
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1))) (PreH6 : (Feasible n d h)) ,
  ((( &( "last" ) )) # Int |->_)
  ** ((( &( "next" ) )) # Int |-> (2))
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1))) (PreH6 : (Feasible n d h)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "last" ) )) # Int |-> (1))
  ** ((( &( "next" ) )) # Int |-> (2))
  ** ((( &( "count" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_14 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2))) (PreH12 : (last = (i + 1))) (PreH13 : (((@Zlength Int) (eu_data)) = count)) (PreH14 : (((@Zlength Int) (ev_data)) = count)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
|--
  “ ((count + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (count + 1)) ”

noncomputable def solver_safety_wit_15 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2))) (PreH12 : (last = (i + 1))) (PreH13 : (((@Zlength Int) (eu_data)) = count)) (PreH14 : (((@Zlength Int) (ev_data)) = count)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2))) (PreH12 : (last = (i + 1))) (PreH13 : (((@Zlength Int) (eu_data)) = count)) (PreH14 : (((@Zlength Int) (ev_data)) = count)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (next))
|--
  “ ((next + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (next + 1)) ”

noncomputable def solver_safety_wit_17 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2))) (PreH12 : (last = (i + 1))) (PreH13 : (((@Zlength Int) (eu_data)) = count)) (PreH14 : (((@Zlength Int) (ev_data)) = count)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (next))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2))) (PreH12 : (last = (i + 1))) (PreH13 : (((@Zlength Int) (eu_data)) = count)) (PreH14 : (((@Zlength Int) (ev_data)) = count)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "next" ) )) # Int |-> ((next + 1)))
  ** ((( &( "last" ) )) # Int |-> (next))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_19 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2))) (PreH12 : (last = (i + 1))) (PreH13 : (((@Zlength Int) (eu_data)) = count)) (PreH14 : (((@Zlength Int) (ev_data)) = count)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "next" ) )) # Int |-> ((next + 1)))
  ** ((( &( "last" ) )) # Int |-> (next))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i >= h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2))) (PreH12 : (last = (i + 1))) (PreH13 : (((@Zlength Int) (eu_data)) = count)) (PreH14 : (((@Zlength Int) (ev_data)) = count)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_21 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i >= h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2))) (PreH12 : (last = (i + 1))) (PreH13 : (((@Zlength Int) (eu_data)) = count)) (PreH14 : (((@Zlength Int) (ev_data)) = count)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (1))
  ** (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_22 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1))) (PreH6 : (Feasible n d h)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (d - h))) (PreH9 : (count = (h + i))) (PreH10 : (next = ((h + i) + 2))) (PreH11 : (i = (0 : Int))) (PreH12 : (last = 1)) (PreH13 : (((@Zlength Int) (eu_data)) = count)) (PreH14 : (((@Zlength Int) (ev_data)) = count)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  “ ((d - h) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (d - h)) ”

noncomputable def solver_safety_wit_23 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1))) (PreH6 : (Feasible n d h)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (d - h))) (PreH9 : (count = (h + i))) (PreH10 : (next = ((h + i) + 2))) (PreH11 : ((0 : Int) < i)) (PreH12 : (last = ((h + i) + 1))) (PreH13 : (((@Zlength Int) (eu_data)) = count)) (PreH14 : (((@Zlength Int) (ev_data)) = count)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  “ ((d - h) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (d - h)) ”

noncomputable def solver_safety_wit_24 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : ((0 : Int) < i)) (PreH13 : (last = ((h + i) + 1))) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
|--
  “ ((count + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (count + 1)) ”

noncomputable def solver_safety_wit_25 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : ((0 : Int) < i)) (PreH13 : (last = ((h + i) + 1))) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_26 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : (i = (0 : Int))) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
|--
  “ ((count + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (count + 1)) ”

noncomputable def solver_safety_wit_27 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : (i = (0 : Int))) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_28 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : ((0 : Int) < i)) (PreH13 : (last = ((h + i) + 1))) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (next))
|--
  “ ((next + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (next + 1)) ”

noncomputable def solver_safety_wit_29 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : ((0 : Int) < i)) (PreH13 : (last = ((h + i) + 1))) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (next))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_30 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : (i = (0 : Int))) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (next))
|--
  “ ((next + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (next + 1)) ”

noncomputable def solver_safety_wit_31 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : (i = (0 : Int))) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (next))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_32 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : ((0 : Int) < i)) (PreH13 : (last = ((h + i) + 1))) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "next" ) )) # Int |-> ((next + 1)))
  ** ((( &( "last" ) )) # Int |-> (next))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_33 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : ((0 : Int) < i)) (PreH13 : (last = ((h + i) + 1))) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "next" ) )) # Int |-> ((next + 1)))
  ** ((( &( "last" ) )) # Int |-> (next))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_34 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : (i = (0 : Int))) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "next" ) )) # Int |-> ((next + 1)))
  ** ((( &( "last" ) )) # Int |-> (next))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_35 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : (i = (0 : Int))) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "next" ) )) # Int |-> ((next + 1)))
  ** ((( &( "last" ) )) # Int |-> (next))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_36 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (d = h)) (PreH2 : (i >= (d - h))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= h)) (PreH6 : (h <= d)) (PreH7 : (d <= (n - 1))) (PreH8 : (Feasible n d h)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (d - h))) (PreH11 : (count = (h + i))) (PreH12 : (next = ((h + i) + 2))) (PreH13 : ((0 : Int) < i)) (PreH14 : (last = ((h + i) + 1))) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  ((( &( "attach" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  “ False ”

noncomputable def solver_safety_wit_37 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (d ≠ h)) (PreH2 : (i >= (d - h))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= h)) (PreH6 : (h <= d)) (PreH7 : (d <= (n - 1))) (PreH8 : (Feasible n d h)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (d - h))) (PreH11 : (count = (h + i))) (PreH12 : (next = ((h + i) + 2))) (PreH13 : ((0 : Int) < i)) (PreH14 : (last = ((h + i) + 1))) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  ((( &( "attach" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_38 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (d ≠ h)) (PreH2 : (i >= (d - h))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= h)) (PreH6 : (h <= d)) (PreH7 : (d <= (n - 1))) (PreH8 : (Feasible n d h)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (d - h))) (PreH11 : (count = (h + i))) (PreH12 : (next = ((h + i) + 2))) (PreH13 : (i = (0 : Int))) (PreH14 : (last = 1)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  ((( &( "attach" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  “ False ”

noncomputable def solver_safety_wit_39 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (d = h)) (PreH2 : (i >= (d - h))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= h)) (PreH6 : (h <= d)) (PreH7 : (d <= (n - 1))) (PreH8 : (Feasible n d h)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (d - h))) (PreH11 : (count = (h + i))) (PreH12 : (next = ((h + i) + 2))) (PreH13 : (i = (0 : Int))) (PreH14 : (last = 1)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  ((( &( "attach" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_40 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d ≠ h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "attach" ) )) # Int |-> (attach))
  ** (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  “ False ”

noncomputable def solver_safety_wit_41 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d ≠ h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "attach" ) )) # Int |-> (attach))
  ** (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  “ False ”

noncomputable def solver_safety_wit_42 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d ≠ h)) (PreH12 : (last = (d + 1))) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "attach" ) )) # Int |-> (attach))
  ** (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  “ False ”

noncomputable def solver_safety_wit_43 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d ≠ h)) (PreH12 : (last = (d + 1))) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "attach" ) )) # Int |-> (attach))
  ** (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  “ False ”

noncomputable def solver_safety_wit_44 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (attach :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "attach" ) )) # Int |-> (attach))
|--
  “ ((count + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (count + 1)) ”

noncomputable def solver_safety_wit_45 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (attach :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "attach" ) )) # Int |-> (attach))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_46 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d ≠ h)) (PreH12 : (last = (d + 1))) (PreH13 : (d ≠ h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (attach :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "attach" ) )) # Int |-> (attach))
|--
  “ ((count + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (count + 1)) ”

noncomputable def solver_safety_wit_47 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d ≠ h)) (PreH12 : (last = (d + 1))) (PreH13 : (d ≠ h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (attach :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "attach" ) )) # Int |-> (attach))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_48 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (attach :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "attach" ) )) # Int |-> (attach))
|--
  “ ((next + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (next + 1)) ”

noncomputable def solver_safety_wit_49 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (attach :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "attach" ) )) # Int |-> (attach))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_50 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d ≠ h)) (PreH12 : (last = (d + 1))) (PreH13 : (d ≠ h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (attach :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "attach" ) )) # Int |-> (attach))
|--
  “ ((next + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (next + 1)) ”

noncomputable def solver_safety_wit_51 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d ≠ h)) (PreH12 : (last = (d + 1))) (PreH13 : (d ≠ h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (attach :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "h" ) )) # Int |-> (h))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "count" ) )) # Int |-> ((count + 1)))
  ** ((( &( "next" ) )) # Int |-> (next))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "attach" ) )) # Int |-> (attach))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1_1 : Prop :=
  (
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n <= 2)) (PreH2 : (d = 1)) (PreH3 : (d >= h)) (PreH4 : (d <= (2 * h))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= h)) (PreH8 : (h <= d)) (PreH9 : (d <= (n - 1))) ,
  (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ”
  &&  (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
) ∨
(
forall (n : Int) (d : Int) (h : Int) ,
forall (PreH1 : (n <= 2)) (PreH2 : (d = 1)) (PreH3 : (d >= h)) (PreH4 : (d <= (2 * h))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= h)) (PreH8 : (h <= d)) (PreH9 : (d <= (n - 1))) ,
  TT && emp 
|--
  “ (Feasible n 1 h) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_1_split_goal_1 : Prop :=
  forall (n : Int) (d : Int) (h : Int) ,
forall (PreH1 : (n <= 2)) (PreH2 : (d = 1)) (PreH3 : (d >= h)) (PreH4 : (d <= (2 * h))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= h)) (PreH8 : (h <= d)) (PreH9 : (d <= (n - 1))) ,
  (Feasible n 1 h)

noncomputable def solver_entail_wit_1_2 : Prop :=
  (
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (d ≠ 1)) (PreH2 : (d >= h)) (PreH3 : (d <= (2 * h))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= h)) (PreH7 : (h <= d)) (PreH8 : (d <= (n - 1))) ,
  (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ”
  &&  (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
) ∨
(
forall (n : Int) (d : Int) (h : Int) ,
forall (PreH1 : (d ≠ 1)) (PreH2 : (d >= h)) (PreH3 : (d <= (2 * h))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= h)) (PreH7 : (h <= d)) (PreH8 : (d <= (n - 1))) ,
  TT && emp 
|--
  “ (Feasible n d h) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_2_split_goal_1 : Prop :=
  forall (n : Int) (d : Int) (h : Int) ,
forall (PreH1 : (d ≠ 1)) (PreH2 : (d >= h)) (PreH3 : (d <= (2 * h))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= h)) (PreH7 : (h <= d)) (PreH8 : (d <= (n - 1))) ,
  (Feasible n d h)

noncomputable def solver_entail_wit_2 : Prop :=
  (
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1))) (PreH6 : (Feasible n d h)) ,
  (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  EX eu_data : (List Int), EX ev_data : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= h) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (2 = ((0 : Int) + 2)) ” &&
  “ (1 = ((0 : Int) + 1)) ” &&
  “ (((@Zlength Int) (eu_data)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (ev_data)) = (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int)))) ”
  &&  (intArray.seg eu (0 : Int) (0 : Int) eu_data)
  ** (intArray.undef_seg eu (0 : Int) (n - 1))
  ** (intArray.seg ev (0 : Int) (0 : Int) ev_data)
  ** (intArray.undef_seg ev (0 : Int) (n - 1))
) ∨
(
forall (n : Int) (d : Int) (h : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1))) (PreH6 : (Feasible n d h)) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (CanonicalEndpoints d h k (Znth k (@List.nil Int) (0 : Int)) (Znth k (@List.nil Int) (0 : Int)))) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 : Prop :=
  forall (n : Int) (d : Int) (h : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1))) (PreH6 : (Feasible n d h)) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (CanonicalEndpoints d h k (Znth k (@List.nil Int) (0 : Int)) (Znth k (@List.nil Int) (0 : Int))))

noncomputable def solver_entail_wit_2_split_goal_2 : Prop :=
  forall (n : Int) (d : Int) (h : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1))) (PreH6 : (Feasible n d h)) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def solver_entail_wit_2_split_goal_3 : Prop :=
  forall (n : Int) (d : Int) (h : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1))) (PreH6 : (Feasible n d h)) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def solver_entail_wit_3 : Prop :=
  (
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2))) (PreH12 : (last = (i + 1))) (PreH13 : (((@Zlength Int) (eu_data)) = count)) (PreH14 : (((@Zlength Int) (ev_data)) = count)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
|--
  EX eu_data_2 : (List Int), EX ev_data_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= h) ” &&
  “ ((count + 1) = (i + 1)) ” &&
  “ ((next + 1) = ((i + 1) + 2)) ” &&
  “ (next = ((i + 1) + 1)) ” &&
  “ (((@Zlength Int) (eu_data_2)) = (count + 1)) ” &&
  “ (((@Zlength Int) (ev_data_2)) = (count + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k eu_data_2 (0 : Int)) (Znth k ev_data_2 (0 : Int)))) ”
  &&  (intArray.seg eu (0 : Int) (count + 1) eu_data_2)
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** (intArray.seg ev (0 : Int) (count + 1) ev_data_2)
  ** (intArray.undef_seg ev (count + 1) (n - 1))
) ∨
(
forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2))) (PreH12 : (last = (i + 1))) (PreH13 : (((@Zlength Int) (eu_data)) = count)) (PreH14 : (((@Zlength Int) (ev_data)) = count)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k (eu_data ++ (last :: (@List.nil Int))) (0 : Int)) (Znth k (ev_data ++ (next :: (@List.nil Int))) (0 : Int)))) ” &&
  “ (((@Zlength Int) ((ev_data ++ ((i + 2) :: (@List.nil Int))))) = (i + 1)) ” &&
  “ (((@Zlength Int) ((eu_data ++ ((i + 1) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2))) (PreH12 : (last = (i + 1))) (PreH13 : (((@Zlength Int) (eu_data)) = count)) (PreH14 : (((@Zlength Int) (ev_data)) = count)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k (eu_data ++ (last :: (@List.nil Int))) (0 : Int)) (Znth k (ev_data ++ (next :: (@List.nil Int))) (0 : Int))))

noncomputable def solver_entail_wit_3_split_goal_2 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2))) (PreH12 : (last = (i + 1))) (PreH13 : (((@Zlength Int) (eu_data)) = count)) (PreH14 : (((@Zlength Int) (ev_data)) = count)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (((@Zlength Int) ((ev_data ++ ((i + 2) :: (@List.nil Int))))) = (i + 1))

noncomputable def solver_entail_wit_3_split_goal_3 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2))) (PreH12 : (last = (i + 1))) (PreH13 : (((@Zlength Int) (eu_data)) = count)) (PreH14 : (((@Zlength Int) (ev_data)) = count)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (((@Zlength Int) ((eu_data ++ ((i + 1) :: (@List.nil Int))))) = (i + 1))

noncomputable def solver_entail_wit_4 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i >= h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2))) (PreH12 : (last = (i + 1))) (PreH13 : (((@Zlength Int) (eu_data)) = count)) (PreH14 : (((@Zlength Int) (ev_data)) = count)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  EX eu_data_2 : (List Int), EX ev_data_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (d - h)) ” &&
  “ (count = (h + (0 : Int))) ” &&
  “ (next = ((h + (0 : Int)) + 2)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (1 = 1) ” &&
  “ (((@Zlength Int) (eu_data_2)) = count) ” &&
  “ (((@Zlength Int) (ev_data_2)) = count) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data_2 (0 : Int)) (Znth k ev_data_2 (0 : Int)))) ”
  &&  (intArray.seg eu (0 : Int) count eu_data_2)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data_2)
  ** (intArray.undef_seg ev count (n - 1))

noncomputable def solver_entail_wit_5_1 : Prop :=
  (
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : ((0 : Int) < i)) (PreH13 : (last = ((h + i) + 1))) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
|--
  EX eu_data_2 : (List Int), EX ev_data_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (d - h)) ” &&
  “ ((count + 1) = (h + (i + 1))) ” &&
  “ ((next + 1) = ((h + (i + 1)) + 2)) ” &&
  “ ((0 : Int) < (i + 1)) ” &&
  “ (next = ((h + (i + 1)) + 1)) ” &&
  “ (((@Zlength Int) (eu_data_2)) = (count + 1)) ” &&
  “ (((@Zlength Int) (ev_data_2)) = (count + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k eu_data_2 (0 : Int)) (Znth k ev_data_2 (0 : Int)))) ”
  &&  (intArray.seg eu (0 : Int) (count + 1) eu_data_2)
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** (intArray.seg ev (0 : Int) (count + 1) ev_data_2)
  ** (intArray.undef_seg ev (count + 1) (n - 1))
) ∨
(
forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : ((0 : Int) < i)) (PreH13 : (last = ((h + i) + 1))) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k (eu_data ++ (last :: (@List.nil Int))) (0 : Int)) (Znth k (ev_data ++ (next :: (@List.nil Int))) (0 : Int)))) ” &&
  “ (((@Zlength Int) ((ev_data ++ (((h + i) + 2) :: (@List.nil Int))))) = ((h + i) + 1)) ” &&
  “ (((@Zlength Int) ((eu_data ++ (((h + i) + 1) :: (@List.nil Int))))) = ((h + i) + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_1_split_goal_1 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : ((0 : Int) < i)) (PreH13 : (last = ((h + i) + 1))) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k (eu_data ++ (last :: (@List.nil Int))) (0 : Int)) (Znth k (ev_data ++ (next :: (@List.nil Int))) (0 : Int))))

noncomputable def solver_entail_wit_5_1_split_goal_2 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : ((0 : Int) < i)) (PreH13 : (last = ((h + i) + 1))) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (((@Zlength Int) ((ev_data ++ (((h + i) + 2) :: (@List.nil Int))))) = ((h + i) + 1))

noncomputable def solver_entail_wit_5_1_split_goal_3 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : ((0 : Int) < i)) (PreH13 : (last = ((h + i) + 1))) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (((@Zlength Int) ((eu_data ++ (((h + i) + 1) :: (@List.nil Int))))) = ((h + i) + 1))

noncomputable def solver_entail_wit_5_2 : Prop :=
  (
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : (i = (0 : Int))) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
|--
  EX eu_data_2 : (List Int), EX ev_data_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (d - h)) ” &&
  “ ((count + 1) = (h + (i + 1))) ” &&
  “ ((next + 1) = ((h + (i + 1)) + 2)) ” &&
  “ ((0 : Int) < (i + 1)) ” &&
  “ (next = ((h + (i + 1)) + 1)) ” &&
  “ (((@Zlength Int) (eu_data_2)) = (count + 1)) ” &&
  “ (((@Zlength Int) (ev_data_2)) = (count + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k eu_data_2 (0 : Int)) (Znth k ev_data_2 (0 : Int)))) ”
  &&  (intArray.seg eu (0 : Int) (count + 1) eu_data_2)
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** (intArray.seg ev (0 : Int) (count + 1) ev_data_2)
  ** (intArray.undef_seg ev (count + 1) (n - 1))
) ∨
(
forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : (i = (0 : Int))) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k (eu_data ++ (last :: (@List.nil Int))) (0 : Int)) (Znth k (ev_data ++ (next :: (@List.nil Int))) (0 : Int)))) ” &&
  “ (((@Zlength Int) ((ev_data ++ (((h + (0 : Int)) + 2) :: (@List.nil Int))))) = ((h + (0 : Int)) + 1)) ” &&
  “ (((@Zlength Int) ((eu_data ++ (1 :: (@List.nil Int))))) = ((h + (0 : Int)) + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_2_split_goal_1 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : (i = (0 : Int))) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k (eu_data ++ (last :: (@List.nil Int))) (0 : Int)) (Znth k (ev_data ++ (next :: (@List.nil Int))) (0 : Int))))

noncomputable def solver_entail_wit_5_2_split_goal_2 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : (i = (0 : Int))) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (((@Zlength Int) ((ev_data ++ (((h + (0 : Int)) + 2) :: (@List.nil Int))))) = ((h + (0 : Int)) + 1))

noncomputable def solver_entail_wit_5_2_split_goal_3 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : (i = (0 : Int))) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (((@Zlength Int) ((eu_data ++ (1 :: (@List.nil Int))))) = ((h + (0 : Int)) + 1))

noncomputable def solver_entail_wit_6_1 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (d ≠ h)) (PreH2 : (i >= (d - h))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= h)) (PreH6 : (h <= d)) (PreH7 : (d <= (n - 1))) (PreH8 : (Feasible n d h)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (d - h))) (PreH11 : (count = (h + i))) (PreH12 : (next = ((h + i) + 2))) (PreH13 : ((0 : Int) < i)) (PreH14 : (last = ((h + i) + 1))) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  EX eu_data_2 : (List Int), EX ev_data_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ (d <= count) ” &&
  “ (count <= (n - 1)) ” &&
  “ (next = (count + 2)) ” &&
  “ (d ≠ h) ” &&
  “ (last = (d + 1)) ” &&
  “ (d ≠ h) ” &&
  “ (1 = 1) ” &&
  “ (((@Zlength Int) (eu_data_2)) = count) ” &&
  “ (((@Zlength Int) (ev_data_2)) = count) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data_2 (0 : Int)) (Znth k ev_data_2 (0 : Int)))) ”
  &&  (intArray.seg eu (0 : Int) count eu_data_2)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data_2)
  ** (intArray.undef_seg ev count (n - 1))

noncomputable def solver_entail_wit_6_2 : Prop :=
  (
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (d = h)) (PreH2 : (i >= (d - h))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= h)) (PreH6 : (h <= d)) (PreH7 : (d <= (n - 1))) (PreH8 : (Feasible n d h)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (d - h))) (PreH11 : (count = (h + i))) (PreH12 : (next = ((h + i) + 2))) (PreH13 : (i = (0 : Int))) (PreH14 : (last = 1)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  EX eu_data_2 : (List Int), EX ev_data_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ (d <= count) ” &&
  “ (count <= (n - 1)) ” &&
  “ (next = (count + 2)) ” &&
  “ (d = h) ” &&
  “ (last = 1) ” &&
  “ (d = h) ” &&
  “ (2 = 2) ” &&
  “ (((@Zlength Int) (eu_data_2)) = count) ” &&
  “ (((@Zlength Int) (ev_data_2)) = count) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data_2 (0 : Int)) (Znth k ev_data_2 (0 : Int)))) ”
  &&  (intArray.seg eu (0 : Int) count eu_data_2)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data_2)
  ** (intArray.undef_seg ev count (n - 1))
) ∨
(
forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (d = h)) (PreH2 : (i >= (d - h))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= h)) (PreH6 : (h <= d)) (PreH7 : (d <= (n - 1))) (PreH8 : (Feasible n d h)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (d - h))) (PreH11 : (count = (h + i))) (PreH12 : (next = ((h + i) + 2))) (PreH13 : (i = (0 : Int))) (PreH14 : (last = 1)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_2_split_goal_1 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (d = h)) (PreH2 : (i >= (d - h))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= h)) (PreH6 : (h <= d)) (PreH7 : (d <= (n - 1))) (PreH8 : (Feasible n d h)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (d - h))) (PreH11 : (count = (h + i))) (PreH12 : (next = ((h + i) + 2))) (PreH13 : (i = (0 : Int))) (PreH14 : (last = 1)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))

noncomputable def solver_entail_wit_7_1 : Prop :=
  (
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (attach :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
|--
  EX eu_data_2 : (List Int), EX ev_data_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ (d <= (count + 1)) ” &&
  “ ((count + 1) <= (n - 1)) ” &&
  “ ((next + 1) = ((count + 1) + 2)) ” &&
  “ (d = h) ” &&
  “ (last = 1) ” &&
  “ (d = h) ” &&
  “ (attach = 2) ” &&
  “ (((@Zlength Int) (eu_data_2)) = (count + 1)) ” &&
  “ (((@Zlength Int) (ev_data_2)) = (count + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k eu_data_2 (0 : Int)) (Znth k ev_data_2 (0 : Int)))) ”
  &&  (intArray.seg eu (0 : Int) (count + 1) eu_data_2)
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** (intArray.seg ev (0 : Int) (count + 1) ev_data_2)
  ** (intArray.undef_seg ev (count + 1) (n - 1))
) ∨
(
forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k (eu_data ++ (attach :: (@List.nil Int))) (0 : Int)) (Znth k (ev_data ++ (next :: (@List.nil Int))) (0 : Int)))) ” &&
  “ (((@Zlength Int) ((ev_data ++ ((count + 2) :: (@List.nil Int))))) = (count + 1)) ” &&
  “ (((@Zlength Int) ((eu_data ++ (2 :: (@List.nil Int))))) = (count + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_1_split_goal_1 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k (eu_data ++ (attach :: (@List.nil Int))) (0 : Int)) (Znth k (ev_data ++ (next :: (@List.nil Int))) (0 : Int))))

noncomputable def solver_entail_wit_7_1_split_goal_2 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (((@Zlength Int) ((ev_data ++ ((count + 2) :: (@List.nil Int))))) = (count + 1))

noncomputable def solver_entail_wit_7_1_split_goal_3 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (((@Zlength Int) ((eu_data ++ (2 :: (@List.nil Int))))) = (count + 1))

noncomputable def solver_entail_wit_7_2 : Prop :=
  (
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d ≠ h)) (PreH12 : (last = (d + 1))) (PreH13 : (d ≠ h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (attach :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
|--
  EX eu_data_2 : (List Int), EX ev_data_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ (d <= (count + 1)) ” &&
  “ ((count + 1) <= (n - 1)) ” &&
  “ ((next + 1) = ((count + 1) + 2)) ” &&
  “ (d ≠ h) ” &&
  “ (last = (d + 1)) ” &&
  “ (d ≠ h) ” &&
  “ (attach = 1) ” &&
  “ (((@Zlength Int) (eu_data_2)) = (count + 1)) ” &&
  “ (((@Zlength Int) (ev_data_2)) = (count + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k eu_data_2 (0 : Int)) (Znth k ev_data_2 (0 : Int)))) ”
  &&  (intArray.seg eu (0 : Int) (count + 1) eu_data_2)
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** (intArray.seg ev (0 : Int) (count + 1) ev_data_2)
  ** (intArray.undef_seg ev (count + 1) (n - 1))
) ∨
(
forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d ≠ h)) (PreH12 : (last = (d + 1))) (PreH13 : (d ≠ h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k (eu_data ++ (attach :: (@List.nil Int))) (0 : Int)) (Znth k (ev_data ++ (next :: (@List.nil Int))) (0 : Int)))) ” &&
  “ (((@Zlength Int) ((ev_data ++ ((count + 2) :: (@List.nil Int))))) = (count + 1)) ” &&
  “ (((@Zlength Int) ((eu_data ++ (1 :: (@List.nil Int))))) = (count + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_2_split_goal_1 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d ≠ h)) (PreH12 : (last = (d + 1))) (PreH13 : (d ≠ h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k (eu_data ++ (attach :: (@List.nil Int))) (0 : Int)) (Znth k (ev_data ++ (next :: (@List.nil Int))) (0 : Int))))

noncomputable def solver_entail_wit_7_2_split_goal_2 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d ≠ h)) (PreH12 : (last = (d + 1))) (PreH13 : (d ≠ h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (((@Zlength Int) ((ev_data ++ ((count + 2) :: (@List.nil Int))))) = (count + 1))

noncomputable def solver_entail_wit_7_2_split_goal_3 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d ≠ h)) (PreH12 : (last = (d + 1))) (PreH13 : (d ≠ h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (((@Zlength Int) ((eu_data ++ (1 :: (@List.nil Int))))) = (count + 1))

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (next > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  EX edges : (List (Int × Int)), EX eu_data_2 : (List Int), EX ev_data_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib.Spec  n d h ((@Option.some (List (Int × Int))) (edges))) ” &&
  “ (count = ((@Zlength (Int × Int)) (edges))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ ((Znth i ev_data_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth i edges __default)))))) ”
  &&  (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data_2)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data_2)
) ∨
(
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (next > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.seg ev (0 : Int) count ev_data)
|--
  EX edges : (List (Int × Int)), EX eu_data_2 : (List Int), EX ev_data_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib.Spec  n d h ((@Option.some (List (Int × Int))) (edges))) ” &&
  “ (count = ((@Zlength (Int × Int)) (edges))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ ((Znth i ev_data_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth i edges __default)))))) ”
  &&  (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data_2)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data_2)
)

noncomputable def solver_return_wit_2 : Prop :=
  (
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (next > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d ≠ h)) (PreH12 : (last = (d + 1))) (PreH13 : (d ≠ h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  EX edges : (List (Int × Int)), EX eu_data_2 : (List Int), EX ev_data_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib.Spec  n d h ((@Option.some (List (Int × Int))) (edges))) ” &&
  “ (count = ((@Zlength (Int × Int)) (edges))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ ((Znth i ev_data_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth i edges __default)))))) ”
  &&  (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data_2)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data_2)
) ∨
(
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (next > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d ≠ h)) (PreH12 : (last = (d + 1))) (PreH13 : (d ≠ h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.seg ev (0 : Int) count ev_data)
|--
  EX edges : (List (Int × Int)), EX eu_data_2 : (List Int), EX ev_data_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib.Spec  n d h ((@Option.some (List (Int × Int))) (edges))) ” &&
  “ (count = ((@Zlength (Int × Int)) (edges))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ ((Znth i ev_data_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth i edges __default)))))) ”
  &&  (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data_2)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data_2)
)

noncomputable def solver_return_wit_3 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (d > (2 * h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) ,
  (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  (“ ((-1) = (-1)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib.Spec  n d h (@Option.none (List (Int × Int)))) ”
  &&  (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1)))
  ||
  (EX edges : (List (Int × Int)), EX eu_data : (List Int), EX ev_data : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib.Spec  n d h ((@Option.some (List (Int × Int))) (edges))) ” &&
  “ ((-1) = ((@Zlength (Int × Int)) (edges))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ ((Znth i ev_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth i edges __default)))))) ”
  &&  (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data))

noncomputable def solver_return_wit_4 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (n > 2)) (PreH2 : (d = 1)) (PreH3 : (d >= h)) (PreH4 : (d <= (2 * h))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= h)) (PreH8 : (h <= d)) (PreH9 : (d <= (n - 1))) ,
  (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  (“ ((-1) = (-1)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib.Spec  n d h (@Option.none (List (Int × Int)))) ”
  &&  (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1)))
  ||
  (EX edges : (List (Int × Int)), EX eu_data : (List Int), EX ev_data : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib.Spec  n d h ((@Option.some (List (Int × Int))) (edges))) ” &&
  “ ((-1) = ((@Zlength (Int × Int)) (edges))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ ((Znth i ev_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth i edges __default)))))) ”
  &&  (intArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (intArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data))

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2))) (PreH12 : (last = (i + 1))) (PreH13 : (((@Zlength Int) (eu_data)) = count)) (PreH14 : (((@Zlength Int) (ev_data)) = count)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  “ (i < h) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= h) ” &&
  “ (count = i) ” &&
  “ (next = (i + 2)) ” &&
  “ (last = (i + 1)) ” &&
  “ (((@Zlength Int) (eu_data)) = count) ” &&
  “ (((@Zlength Int) (ev_data)) = count) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int)))) ”
  &&  (((eu + (count * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2))) (PreH12 : (last = (i + 1))) (PreH13 : (((@Zlength Int) (eu_data)) = count)) (PreH14 : (((@Zlength Int) (ev_data)) = count)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  “ (i < h) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= h) ” &&
  “ (count = i) ” &&
  “ (next = (i + 2)) ” &&
  “ (last = (i + 1)) ” &&
  “ (((@Zlength Int) (eu_data)) = count) ” &&
  “ (((@Zlength Int) (ev_data)) = count) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int)))) ”
  &&  (((ev + (count * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)

noncomputable def solver_partial_solve_wit_3 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : ((0 : Int) < i)) (PreH13 : (last = ((h + i) + 1))) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  “ (i < (d - h)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (d - h)) ” &&
  “ (count = (h + i)) ” &&
  “ (next = ((h + i) + 2)) ” &&
  “ ((0 : Int) < i) ” &&
  “ (last = ((h + i) + 1)) ” &&
  “ (((@Zlength Int) (eu_data)) = count) ” &&
  “ (((@Zlength Int) (ev_data)) = count) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int)))) ”
  &&  (((eu + (count * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))

noncomputable def solver_partial_solve_wit_4 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : (i = (0 : Int))) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  “ (i < (d - h)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (d - h)) ” &&
  “ (count = (h + i)) ” &&
  “ (next = ((h + i) + 2)) ” &&
  “ (i = (0 : Int)) ” &&
  “ (last = 1) ” &&
  “ (((@Zlength Int) (eu_data)) = count) ” &&
  “ (((@Zlength Int) (ev_data)) = count) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int)))) ”
  &&  (((eu + (count * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))

noncomputable def solver_partial_solve_wit_5 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : ((0 : Int) < i)) (PreH13 : (last = ((h + i) + 1))) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  “ (i < (d - h)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (d - h)) ” &&
  “ (count = (h + i)) ” &&
  “ (next = ((h + i) + 2)) ” &&
  “ ((0 : Int) < i) ” &&
  “ (last = ((h + i) + 1)) ” &&
  “ (((@Zlength Int) (eu_data)) = count) ” &&
  “ (((@Zlength Int) (ev_data)) = count) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int)))) ”
  &&  (((ev + (count * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)

noncomputable def solver_partial_solve_wit_6 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : (i = (0 : Int))) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  “ (i < (d - h)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (d - h)) ” &&
  “ (count = (h + i)) ” &&
  “ (next = ((h + i) + 2)) ” &&
  “ (i = (0 : Int)) ” &&
  “ (last = 1) ” &&
  “ (((@Zlength Int) (eu_data)) = count) ” &&
  “ (((@Zlength Int) (ev_data)) = count) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int)))) ”
  &&  (((ev + (count * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)

noncomputable def solver_partial_solve_wit_7 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  “ (next <= n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ (d <= count) ” &&
  “ (count <= (n - 1)) ” &&
  “ (next = (count + 2)) ” &&
  “ (d = h) ” &&
  “ (last = 1) ” &&
  “ (d = h) ” &&
  “ (attach = 2) ” &&
  “ (((@Zlength Int) (eu_data)) = count) ” &&
  “ (((@Zlength Int) (ev_data)) = count) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int)))) ”
  &&  (((eu + (count * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))

noncomputable def solver_partial_solve_wit_8 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d ≠ h)) (PreH12 : (last = (d + 1))) (PreH13 : (d ≠ h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.undef_seg eu count (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  “ (next <= n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ (d <= count) ” &&
  “ (count <= (n - 1)) ” &&
  “ (next = (count + 2)) ” &&
  “ (d ≠ h) ” &&
  “ (last = (d + 1)) ” &&
  “ (d ≠ h) ” &&
  “ (attach = 1) ” &&
  “ (((@Zlength Int) (eu_data)) = count) ” &&
  “ (((@Zlength Int) (ev_data)) = count) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int)))) ”
  &&  (((eu + (count * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) count eu_data)
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))

noncomputable def solver_partial_solve_wit_9 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (attach :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  “ (next <= n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ (d <= count) ” &&
  “ (count <= (n - 1)) ” &&
  “ (next = (count + 2)) ” &&
  “ (d = h) ” &&
  “ (last = 1) ” &&
  “ (d = h) ” &&
  “ (attach = 2) ” &&
  “ (((@Zlength Int) (eu_data)) = count) ” &&
  “ (((@Zlength Int) (ev_data)) = count) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int)))) ”
  &&  (((ev + (count * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (attach :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)

noncomputable def solver_partial_solve_wit_10 : Prop :=
  forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d ≠ h)) (PreH12 : (last = (d + 1))) (PreH13 : (d ≠ h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (attach :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)
  ** (intArray.undef_seg ev count (n - 1))
|--
  “ (next <= n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ (d <= count) ” &&
  “ (count <= (n - 1)) ” &&
  “ (next = (count + 2)) ” &&
  “ (d ≠ h) ” &&
  “ (last = (d + 1)) ” &&
  “ (d ≠ h) ” &&
  “ (attach = 1) ” &&
  “ (((@Zlength Int) (eu_data)) = count) ” &&
  “ (((@Zlength Int) (ev_data)) = count) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int)))) ”
  &&  (((ev + (count * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ev (count + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (count + 1) (eu_data ++ (attach :: (@List.nil Int))))
  ** (intArray.undef_seg eu (count + 1) (n - 1))
  ** (intArray.seg ev (0 : Int) count ev_data)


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
  proof_of_solver_entail_wit_4 : solver_entail_wit_4
  proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1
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
  proof_of_solver_entail_wit_1_1 : solver_entail_wit_1_1
  proof_of_solver_entail_wit_1_2 : solver_entail_wit_1_2
  proof_of_solver_entail_wit_2 : solver_entail_wit_2
  proof_of_solver_entail_wit_3 : solver_entail_wit_3
  proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1
  proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2
  proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2
  proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1
  proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2
  proof_of_solver_return_wit_1 : solver_return_wit_1
  proof_of_solver_return_wit_2 : solver_return_wit_2
  proof_of_solver_return_wit_3 : solver_return_wit_3
  proof_of_solver_return_wit_4 : solver_return_wit_4

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_goal
