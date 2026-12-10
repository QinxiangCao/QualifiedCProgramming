import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P020_1994B_fun_game_lib
import SimpleC.stdlib.string_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P020_1994B_fun_game_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P020_1994B_fun_game_lib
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
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (source)))) (PreH2 : (n = ((@Zlength Int) (target)))) (PreH3 : (1 <= ((@Zlength Int) (source)))) (PreH4 : (((@Zlength Int) (source)) <= 200000)) (PreH5 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (source)))) -> (((Znth i source (0 : Int)) = 48) ∨ ((Znth i source (0 : Int)) = 49)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (target)))) -> (((Znth i target (0 : Int)) = 48) ∨ ((Znth i target (0 : Int)) = 49)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (source)))) (PreH3 : (n = ((@Zlength Int) (target)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 200000)) (PreH6 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) ,
  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ (48 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 48) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 48)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) ,
  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 48)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) ,
  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ False ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i = n)) (PreH2 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 48)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (source)))) (PreH5 : (n = ((@Zlength Int) (target)))) (PreH6 : (1 <= ((@Zlength Int) (source)))) (PreH7 : (((@Zlength Int) (source)) <= 200000)) (PreH8 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) ,
  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ False ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) (retval : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.strncmp_result  source target n retval)) (PreH2 : (n = ((@Zlength Int) (source)))) (PreH3 : (n = ((@Zlength Int) (target)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 200000)) (PreH6 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH9 : (i = n)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth k source (0 : Int)) = 48))) (PreH11 : ( SimpleC.stdlib.string_lib.valid_string  source)) (PreH12 : ( SimpleC.stdlib.string_lib.valid_string  target)) (PreH13 : (( SimpleC.stdlib.string_lib.string_length  (source)) = n)) (PreH14 : (( SimpleC.stdlib.string_lib.string_length  (target)) = n)) ,
  ( SimpleC.stdlib.string_lib.store_string  s source)
  ** ( SimpleC.stdlib.string_lib.store_string  t target)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 48)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (source)))) (PreH5 : (n = ((@Zlength Int) (target)))) (PreH6 : (1 <= ((@Zlength Int) (source)))) (PreH7 : (((@Zlength Int) (source)) <= 200000)) (PreH8 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) ,
  ((( &( "j" ) )) # Int |->_)
  ** (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j < i)) (PreH2 : (n = ((@Zlength Int) (source)))) (PreH3 : (n = ((@Zlength Int) (target)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 200000)) (PreH6 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((Znth i source (0 : Int)) = 49)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= i)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth k target (0 : Int)) = 48))) ,
  (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ (48 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 48) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 48)) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((Znth i source (0 : Int)) = 49)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= i)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth k target (0 : Int)) = 48))) ,
  (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (n = ((@Zlength Int) (source)))) (PreH3 : (n = ((@Zlength Int) (target)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 200000)) (PreH6 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((Znth i source (0 : Int)) = 49)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= i)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth k target (0 : Int)) = 48))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 48)) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((Znth i source (0 : Int)) = 49)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= i)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth k target (0 : Int)) = 48))) ,
  (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 48)) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((Znth i source (0 : Int)) = 49)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= i)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth k target (0 : Int)) = 48))) ,
  (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (source)))) (PreH2 : (n = ((@Zlength Int) (target)))) (PreH3 : (1 <= ((@Zlength Int) (source)))) (PreH4 : (((@Zlength Int) (source)) <= 200000)) (PreH5 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (source)))) -> (((Znth i source (0 : Int)) = 48) ∨ ((Znth i source (0 : Int)) = 49)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (target)))) -> (((Znth i target (0 : Int)) = 48) ∨ ((Znth i target (0 : Int)) = 49)))) ,
  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (n = ((@Zlength Int) (target))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 200000) ” &&
  “ (((@Zlength Int) (target)) = ((@Zlength Int) (source))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth k source (0 : Int)) = 48)) ”
  &&  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (n + 1) 200005)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (source)))) (PreH2 : (n = ((@Zlength Int) (target)))) (PreH3 : (1 <= ((@Zlength Int) (source)))) (PreH4 : (((@Zlength Int) (source)) <= 200000)) (PreH5 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (source)))) -> (((Znth i source (0 : Int)) = 48) ∨ ((Znth i source (0 : Int)) = 49)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (target)))) -> (((Znth i target (0 : Int)) = 48) ∨ ((Znth i target (0 : Int)) = 49)))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth k source (0 : Int)) = 48)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (source)))) (PreH2 : (n = ((@Zlength Int) (target)))) (PreH3 : (1 <= ((@Zlength Int) (source)))) (PreH4 : (((@Zlength Int) (source)) <= 200000)) (PreH5 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (source)))) -> (((Znth i source (0 : Int)) = 48) ∨ ((Znth i source (0 : Int)) = 49)))) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (target)))) -> (((Znth i target (0 : Int)) = 48) ∨ ((Znth i target (0 : Int)) = 49)))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth k source (0 : Int)) = 48))

noncomputable def solver_entail_wit_2 : Prop :=
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 48)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) ,
  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (n = ((@Zlength Int) (target))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 200000) ” &&
  “ (((@Zlength Int) (target)) = ((@Zlength Int) (source))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((Znth k source (0 : Int)) = 48)) ”
  &&  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (n + 1) 200005)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 48)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((Znth k source (0 : Int)) = 48)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 48)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((Znth k source (0 : Int)) = 48))

noncomputable def solver_entail_wit_3 : Prop :=
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i = n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) ,
  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (n = ((@Zlength Int) (target))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 200000) ” &&
  “ (((@Zlength Int) (target)) = ((@Zlength Int) (source))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49))) ” &&
  “ (i = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth k source (0 : Int)) = 48)) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  source) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  target) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (source)) = n) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (target)) = n) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s source)
  ** (charArray.undef_seg s (n + 1) 200005)
  ** ( SimpleC.stdlib.string_lib.store_string  t target)
  ** (charArray.undef_seg t (n + 1) 200005)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i = n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) ,
  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (( SimpleC.stdlib.string_lib.string_length  (target)) = n) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (source)) = n) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  target) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  source) ”
  &&  (charArray.full t (( SimpleC.stdlib.string_lib.string_length  (target)) + 1) ( SimpleC.stdlib.string_lib.c_string  (target)))
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (source)) + 1) ( SimpleC.stdlib.string_lib.c_string  (source)))
)

noncomputable def solver_entail_wit_3_split_goal_1 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i = n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) ,
  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (( SimpleC.stdlib.string_lib.string_length  (target)) = n) ”

noncomputable def solver_entail_wit_3_split_goal_2 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i = n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) ,
  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (( SimpleC.stdlib.string_lib.string_length  (source)) = n) ”

noncomputable def solver_entail_wit_3_split_goal_3 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i = n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) ,
  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  target) ”

noncomputable def solver_entail_wit_3_split_goal_4 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i = n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) ,
  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  source) ”

noncomputable def solver_entail_wit_3_split_goal_spatial : Prop :=
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i = n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) ,
  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
|--
  (charArray.full t (( SimpleC.stdlib.string_lib.string_length  (target)) + 1) ( SimpleC.stdlib.string_lib.c_string  (target)))
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (source)) + 1) ( SimpleC.stdlib.string_lib.c_string  (source)))

noncomputable def solver_entail_wit_4 : Prop :=
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 48)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (source)))) (PreH5 : (n = ((@Zlength Int) (target)))) (PreH6 : (1 <= ((@Zlength Int) (source)))) (PreH7 : (((@Zlength Int) (source)) <= 200000)) (PreH8 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) ,
  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (n = ((@Zlength Int) (target))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 200000) ” &&
  “ (((@Zlength Int) (target)) = ((@Zlength Int) (source))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i source (0 : Int)) = 49) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth k target (0 : Int)) = 48)) ”
  &&  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (n + 1) 200005)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 48)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (source)))) (PreH5 : (n = ((@Zlength Int) (target)))) (PreH6 : (1 <= ((@Zlength Int) (source)))) (PreH7 : (((@Zlength Int) (source)) <= 200000)) (PreH8 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth k target (0 : Int)) = 48)) ” &&
  “ ((Znth i source (0 : Int)) = 49) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 48)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (source)))) (PreH5 : (n = ((@Zlength Int) (target)))) (PreH6 : (1 <= ((@Zlength Int) (source)))) (PreH7 : (((@Zlength Int) (source)) <= 200000)) (PreH8 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((Znth k target (0 : Int)) = 48))

noncomputable def solver_entail_wit_4_split_goal_2 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i ≠ n)) (PreH2 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 48)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (source)))) (PreH5 : (n = ((@Zlength Int) (target)))) (PreH6 : (1 <= ((@Zlength Int) (source)))) (PreH7 : (((@Zlength Int) (source)) <= 200000)) (PreH8 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) ,
  ((Znth i source (0 : Int)) = 49)

noncomputable def solver_entail_wit_5 : Prop :=
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 48)) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((Znth i source (0 : Int)) = 49)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= i)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth k target (0 : Int)) = 48))) ,
  (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (n = ((@Zlength Int) (target))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 200000) ” &&
  “ (((@Zlength Int) (target)) = ((@Zlength Int) (source))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i source (0 : Int)) = 49) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (j + 1))) -> ((Znth k target (0 : Int)) = 48)) ”
  &&  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (n + 1) 200005)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 48)) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((Znth i source (0 : Int)) = 49)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= i)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth k target (0 : Int)) = 48))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (j + 1))) -> ((Znth k target (0 : Int)) = 48)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 48)) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((Znth i source (0 : Int)) = 49)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= i)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth k target (0 : Int)) = 48))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (j + 1))) -> ((Znth k target (0 : Int)) = 48))

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (n = ((@Zlength Int) (source)))) (PreH3 : (n = ((@Zlength Int) (target)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 200000)) (PreH6 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((Znth i source (0 : Int)) = 49)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= i)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth k target (0 : Int)) = 48))) ,
  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P020_1994B_fun_game_lib.Spec  source target 1) ”
  &&  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (n + 1) 200005)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (n = ((@Zlength Int) (source)))) (PreH3 : (n = ((@Zlength Int) (target)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 200000)) (PreH6 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((Znth i source (0 : Int)) = 49)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= i)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth k target (0 : Int)) = 48))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P020_1994B_fun_game_lib.Spec  source target 1) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (n = ((@Zlength Int) (source)))) (PreH3 : (n = ((@Zlength Int) (target)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 200000)) (PreH6 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((Znth i source (0 : Int)) = 49)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= i)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth k target (0 : Int)) = 48))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P020_1994B_fun_game_lib.Spec  source target 1)

noncomputable def solver_return_wit_2 : Prop :=
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 48)) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((Znth i source (0 : Int)) = 49)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= i)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth k target (0 : Int)) = 48))) ,
  (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P020_1994B_fun_game_lib.Spec  source target (0 : Int)) ”
  &&  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (n + 1) 200005)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 48)) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((Znth i source (0 : Int)) = 49)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= i)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth k target (0 : Int)) = 48))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P020_1994B_fun_game_lib.Spec  source target (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_2_split_goal_1 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 48)) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : ((Znth i source (0 : Int)) = 49)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= i)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth k target (0 : Int)) = 48))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P020_1994B_fun_game_lib.Spec  source target (0 : Int))

noncomputable def solver_return_wit_3 : Prop :=
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.strncmp_result  source target n retval)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : (i = n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth k source (0 : Int)) = 48))) (PreH12 : ( SimpleC.stdlib.string_lib.valid_string  source)) (PreH13 : ( SimpleC.stdlib.string_lib.valid_string  target)) (PreH14 : (( SimpleC.stdlib.string_lib.string_length  (source)) = n)) (PreH15 : (( SimpleC.stdlib.string_lib.string_length  (target)) = n)) ,
  ( SimpleC.stdlib.string_lib.store_string  s source)
  ** ( SimpleC.stdlib.string_lib.store_string  t target)
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P020_1994B_fun_game_lib.Spec  source target (0 : Int)) ”
  &&  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (n + 1) 200005)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.strncmp_result  source target n retval)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : (i = n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth k source (0 : Int)) = 48))) (PreH12 : ( SimpleC.stdlib.string_lib.valid_string  source)) (PreH13 : ( SimpleC.stdlib.string_lib.valid_string  target)) (PreH14 : (( SimpleC.stdlib.string_lib.string_length  (source)) = n)) (PreH15 : (( SimpleC.stdlib.string_lib.string_length  (target)) = n)) ,
  (charArray.full t (( SimpleC.stdlib.string_lib.string_length  (target)) + 1) ( SimpleC.stdlib.string_lib.c_string  (target)))
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (source)) + 1) ( SimpleC.stdlib.string_lib.c_string  (source)))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P020_1994B_fun_game_lib.Spec  source target (0 : Int)) ”
  &&  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
)

noncomputable def solver_return_wit_3_split_goal_1 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.strncmp_result  source target n retval)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : (i = n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth k source (0 : Int)) = 48))) (PreH12 : ( SimpleC.stdlib.string_lib.valid_string  source)) (PreH13 : ( SimpleC.stdlib.string_lib.valid_string  target)) (PreH14 : (( SimpleC.stdlib.string_lib.string_length  (source)) = n)) (PreH15 : (( SimpleC.stdlib.string_lib.string_length  (target)) = n)) ,
  (charArray.full t (( SimpleC.stdlib.string_lib.string_length  (target)) + 1) ( SimpleC.stdlib.string_lib.c_string  (target)))
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (source)) + 1) ( SimpleC.stdlib.string_lib.c_string  (source)))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P020_1994B_fun_game_lib.Spec  source target (0 : Int)) ”

noncomputable def solver_return_wit_3_split_goal_spatial : Prop :=
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.strncmp_result  source target n retval)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : (i = n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth k source (0 : Int)) = 48))) (PreH12 : ( SimpleC.stdlib.string_lib.valid_string  source)) (PreH13 : ( SimpleC.stdlib.string_lib.valid_string  target)) (PreH14 : (( SimpleC.stdlib.string_lib.string_length  (source)) = n)) (PreH15 : (( SimpleC.stdlib.string_lib.string_length  (target)) = n)) ,
  (charArray.full t (( SimpleC.stdlib.string_lib.string_length  (target)) + 1) ( SimpleC.stdlib.string_lib.c_string  (target)))
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (source)) + 1) ( SimpleC.stdlib.string_lib.c_string  (source)))
|--
  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_return_wit_4 : Prop :=
  (
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.strncmp_result  source target n retval)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : (i = n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth k source (0 : Int)) = 48))) (PreH12 : ( SimpleC.stdlib.string_lib.valid_string  source)) (PreH13 : ( SimpleC.stdlib.string_lib.valid_string  target)) (PreH14 : (( SimpleC.stdlib.string_lib.string_length  (source)) = n)) (PreH15 : (( SimpleC.stdlib.string_lib.string_length  (target)) = n)) ,
  ( SimpleC.stdlib.string_lib.store_string  s source)
  ** ( SimpleC.stdlib.string_lib.store_string  t target)
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P020_1994B_fun_game_lib.Spec  source target 1) ”
  &&  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (n + 1) 200005)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.strncmp_result  source target n retval)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : (i = n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth k source (0 : Int)) = 48))) (PreH12 : ( SimpleC.stdlib.string_lib.valid_string  source)) (PreH13 : ( SimpleC.stdlib.string_lib.valid_string  target)) (PreH14 : (( SimpleC.stdlib.string_lib.string_length  (source)) = n)) (PreH15 : (( SimpleC.stdlib.string_lib.string_length  (target)) = n)) ,
  (charArray.full t (( SimpleC.stdlib.string_lib.string_length  (target)) + 1) ( SimpleC.stdlib.string_lib.c_string  (target)))
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (source)) + 1) ( SimpleC.stdlib.string_lib.c_string  (source)))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P020_1994B_fun_game_lib.Spec  source target 1) ”
  &&  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
)

noncomputable def solver_return_wit_4_split_goal_1 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.strncmp_result  source target n retval)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : (i = n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth k source (0 : Int)) = 48))) (PreH12 : ( SimpleC.stdlib.string_lib.valid_string  source)) (PreH13 : ( SimpleC.stdlib.string_lib.valid_string  target)) (PreH14 : (( SimpleC.stdlib.string_lib.string_length  (source)) = n)) (PreH15 : (( SimpleC.stdlib.string_lib.string_length  (target)) = n)) ,
  (charArray.full t (( SimpleC.stdlib.string_lib.string_length  (target)) + 1) ( SimpleC.stdlib.string_lib.c_string  (target)))
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (source)) + 1) ( SimpleC.stdlib.string_lib.c_string  (source)))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P020_1994B_fun_game_lib.Spec  source target 1) ”

noncomputable def solver_return_wit_4_split_goal_spatial : Prop :=
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ( SimpleC.stdlib.string_lib.strncmp_result  source target n retval)) (PreH3 : (n = ((@Zlength Int) (source)))) (PreH4 : (n = ((@Zlength Int) (target)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 200000)) (PreH7 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH10 : (i = n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth k source (0 : Int)) = 48))) (PreH12 : ( SimpleC.stdlib.string_lib.valid_string  source)) (PreH13 : ( SimpleC.stdlib.string_lib.valid_string  target)) (PreH14 : (( SimpleC.stdlib.string_lib.string_length  (source)) = n)) (PreH15 : (( SimpleC.stdlib.string_lib.string_length  (target)) = n)) ,
  (charArray.full t (( SimpleC.stdlib.string_lib.string_length  (target)) + 1) ( SimpleC.stdlib.string_lib.c_string  (target)))
  ** (charArray.full s (( SimpleC.stdlib.string_lib.string_length  (source)) + 1) ( SimpleC.stdlib.string_lib.c_string  (source)))
|--
  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (source)))) (PreH3 : (n = ((@Zlength Int) (target)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 200000)) (PreH6 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) ,
  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (n = ((@Zlength Int) (target))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 200000) ” &&
  “ (((@Zlength Int) (target)) = ((@Zlength Int) (source))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (n + 1) 200005)

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (source)))) (PreH2 : (n = ((@Zlength Int) (target)))) (PreH3 : (1 <= ((@Zlength Int) (source)))) (PreH4 : (((@Zlength Int) (source)) <= 200000)) (PreH5 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH8 : (i = n)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth k source (0 : Int)) = 48))) (PreH10 : ( SimpleC.stdlib.string_lib.valid_string  source)) (PreH11 : ( SimpleC.stdlib.string_lib.valid_string  target)) (PreH12 : (( SimpleC.stdlib.string_lib.string_length  (source)) = n)) (PreH13 : (( SimpleC.stdlib.string_lib.string_length  (target)) = n)) ,
  ( SimpleC.stdlib.string_lib.store_string  s source)
  ** (charArray.undef_seg s (n + 1) 200005)
  ** ( SimpleC.stdlib.string_lib.store_string  t target)
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ ( SimpleC.stdlib.string_lib.valid_string  source) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  target) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (source)) < INT_MAX) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (target)) < INT_MAX) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (n = ((@Zlength Int) (target))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 200000) ” &&
  “ (((@Zlength Int) (target)) = ((@Zlength Int) (source))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49))) ” &&
  “ (i = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((Znth k source (0 : Int)) = 48)) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  source) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  target) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (source)) = n) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (target)) = n) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s source)
  ** ( SimpleC.stdlib.string_lib.store_string  t target)
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.undef_seg t (n + 1) 200005)

noncomputable def solver_partial_solve_wit_3 : Prop :=
  forall (source : (List Int)) (target : (List Int)) (s : Int) (t : Int) (n : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j < i)) (PreH2 : (n = ((@Zlength Int) (source)))) (PreH3 : (n = ((@Zlength Int) (target)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 200000)) (PreH6 : (((@Zlength Int) (target)) = ((@Zlength Int) (source)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((Znth i source (0 : Int)) = 49)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= i)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth k target (0 : Int)) = 48))) ,
  (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.full t (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (n + 1) 200005)
|--
  “ (j < i) ” &&
  “ (n = ((@Zlength Int) (source))) ” &&
  “ (n = ((@Zlength Int) (target))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 200000) ” &&
  “ (((@Zlength Int) (target)) = ((@Zlength Int) (source))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> (((Znth k source (0 : Int)) = 48) ∨ ((Znth k source (0 : Int)) = 49))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> (((Znth k target (0 : Int)) = 48) ∨ ((Znth k target (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i source (0 : Int)) = 49) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((Znth k source (0 : Int)) = 48)) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < j)) -> ((Znth k target (0 : Int)) = 48)) ”
  &&  (((t + (j * sizeof(CHAR)))) # Char |-> ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i t j (0 : Int) (n + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (n + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
  ** (charArray.undef_seg t (n + 1) 200005)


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
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2 : solver_entail_wit_2
  proof_of_solver_entail_wit_3 : solver_entail_wit_3
  proof_of_solver_entail_wit_4 : solver_entail_wit_4
  proof_of_solver_entail_wit_5 : solver_entail_wit_5
  proof_of_solver_return_wit_1 : solver_return_wit_1
  proof_of_solver_return_wit_2 : solver_return_wit_2
  proof_of_solver_return_wit_3 : solver_return_wit_3
  proof_of_solver_return_wit_4 : solver_return_wit_4

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P020_1994B_fun_game_goal
