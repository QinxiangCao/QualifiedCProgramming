import SimpleC.SL.LeanPrinterPrelude

import SimpleC.stdlib.string_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Engineering.string.memchr_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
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

noncomputable def memchr_safety_wit_1 : Prop :=
  forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH2 : (((@Zlength Int) (bytes)) = n)) (PreH3 : ((0 : Int) <= c)) (PreH4 : (c <= 127)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full s n bytes)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def memchr_safety_wit_2 : Prop :=
  forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i bytes (0 : Int)) ≠ c)) (PreH2 : (i < n)) (PreH3 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH4 : (((@Zlength Int) (bytes)) = n)) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= 127)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))) ,
  (charArray.full s n bytes)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def memchr_safety_wit_3 : Prop :=
  forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH3 : (((@Zlength Int) (bytes)) = n)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full s n bytes)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def memchr_entail_wit_1 : Prop :=
  (
forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH2 : (((@Zlength Int) (bytes)) = n)) (PreH3 : ((0 : Int) <= c)) (PreH4 : (c <= 127)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) ,
  (charArray.full s n bytes)
|--
  “ ( SimpleC.stdlib.string_lib.all_ascii  bytes) ” &&
  “ (((@Zlength Int) (bytes)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 127) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c)) ”
  &&  (charArray.full s n bytes)
) ∨
(
forall (bytes : (List Int)) (c : Int) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH2 : (((@Zlength Int) (bytes)) = n)) (PreH3 : ((0 : Int) <= c)) (PreH4 : (c <= 127)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c)) ”
  &&  emp
)

noncomputable def memchr_entail_wit_1_split_goal_1 : Prop :=
  forall (bytes : (List Int)) (c : Int) (n : Int) ,
forall (PreH1 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH2 : (((@Zlength Int) (bytes)) = n)) (PreH3 : ((0 : Int) <= c)) (PreH4 : (c <= 127)) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n < INT_MAX)) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))

noncomputable def memchr_entail_wit_2 : Prop :=
  (
forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i bytes (0 : Int)) ≠ c)) (PreH2 : (i < n)) (PreH3 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH4 : (((@Zlength Int) (bytes)) = n)) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= 127)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))) ,
  (charArray.full s n bytes)
|--
  “ ( SimpleC.stdlib.string_lib.all_ascii  bytes) ” &&
  “ (((@Zlength Int) (bytes)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 127) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c)) ”
  &&  (charArray.full s n bytes)
) ∨
(
forall (bytes : (List Int)) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i bytes (0 : Int)) ≠ c)) (PreH2 : (i < n)) (PreH3 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH4 : (((@Zlength Int) (bytes)) = n)) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= 127)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c)) ”
  &&  emp
)

noncomputable def memchr_entail_wit_2_split_goal_1 : Prop :=
  forall (bytes : (List Int)) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i bytes (0 : Int)) ≠ c)) (PreH2 : (i < n)) (PreH3 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH4 : (((@Zlength Int) (bytes)) = n)) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= 127)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))

noncomputable def memchr_return_wit_1 : Prop :=
  (
forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH3 : (((@Zlength Int) (bytes)) = n)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))) ,
  (charArray.full s n bytes)
|--
  “ ( SimpleC.stdlib.string_lib.memchr_result  bytes c n (0 : Int) s) ”
  &&  (charArray.full s n bytes)
) ∨
(
forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH3 : (((@Zlength Int) (bytes)) = n)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.string_lib.memchr_result  bytes c n (0 : Int) s) ”
  &&  emp
)

noncomputable def memchr_return_wit_1_split_goal_1 : Prop :=
  forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH3 : (((@Zlength Int) (bytes)) = n)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))) ,
  ( SimpleC.stdlib.string_lib.memchr_result  bytes c n (0 : Int) s)

noncomputable def memchr_return_wit_2 : Prop :=
  (
forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i bytes (0 : Int)) = c)) (PreH2 : (i < n)) (PreH3 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH4 : (((@Zlength Int) (bytes)) = n)) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= 127)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))) ,
  (charArray.full s n bytes)
|--
  “ ( SimpleC.stdlib.string_lib.memchr_result  bytes c n (s + (i * sizeof(CHAR))) s) ”
  &&  (charArray.full s n bytes)
) ∨
(
forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i bytes (0 : Int)) = c)) (PreH2 : (i < n)) (PreH3 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH4 : (((@Zlength Int) (bytes)) = n)) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= 127)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))) ,
  TT && emp 
|--
  “ ( SimpleC.stdlib.string_lib.memchr_result  bytes c n (s + (i * sizeof(CHAR))) s) ”
  &&  emp
)

noncomputable def memchr_return_wit_2_split_goal_1 : Prop :=
  forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((Znth i bytes (0 : Int)) = c)) (PreH2 : (i < n)) (PreH3 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH4 : (((@Zlength Int) (bytes)) = n)) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= 127)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))) ,
  ( SimpleC.stdlib.string_lib.memchr_result  bytes c n (s + (i * sizeof(CHAR))) s)

noncomputable def memchr_partial_solve_wit_1 : Prop :=
  forall (bytes : (List Int)) (s : Int) (c : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ( SimpleC.stdlib.string_lib.all_ascii  bytes)) (PreH3 : (((@Zlength Int) (bytes)) = n)) (PreH4 : ((0 : Int) <= c)) (PreH5 : (c <= 127)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c))) ,
  (charArray.full s n bytes)
|--
  “ (i < n) ” &&
  “ ( SimpleC.stdlib.string_lib.all_ascii  bytes) ” &&
  “ (((@Zlength Int) (bytes)) = n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 127) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (bytes) ((0 : Int))) ≠ c)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i bytes (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) n bytes)


structure VC_Correct : Type where
  proof_of_memchr_safety_wit_1 : memchr_safety_wit_1
  proof_of_memchr_safety_wit_2 : memchr_safety_wit_2
  proof_of_memchr_safety_wit_3 : memchr_safety_wit_3
  proof_of_memchr_partial_solve_wit_1 : memchr_partial_solve_wit_1
  proof_of_memchr_entail_wit_1 : memchr_entail_wit_1
  proof_of_memchr_entail_wit_2 : memchr_entail_wit_2
  proof_of_memchr_return_wit_1 : memchr_return_wit_1
  proof_of_memchr_return_wit_2 : memchr_return_wit_2

end SimpleC.EE.LLM_bench.Engineering.string.memchr_goal
