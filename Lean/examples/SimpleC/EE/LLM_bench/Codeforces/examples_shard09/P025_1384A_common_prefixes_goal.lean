import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P025_1384A_common_prefixes_lib
import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P025_1384A_common_prefixes_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P025_1384A_common_prefixes_lib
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
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50)))) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full a n prefix_lengths)
  ** (charArray2.undef_full out (n + 1) 201)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50)))) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= 200)) (PreH7 : (InitialRowProgress n j rows)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  “ (200 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 200) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j < 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows)) ,
  (charArray2.mixed_full out (n + 1) 201 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((0 : Int)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (97))) ((Znth (0 : Int) rows __default)))) (rows)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full a n prefix_lengths)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j < 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows)) ,
  (charArray2.mixed_full out (n + 1) 201 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((0 : Int)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (97))) ((Znth (0 : Int) rows __default)))) (rows)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full a n prefix_lengths)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (PreH1 : (j < 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (PreH1 : (j < 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  “ (97 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 97) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (PreH1 : (j >= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (PreH1 : (j >= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  “ (200 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 200) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (PreH1 : (j >= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j >= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (charArray2.mixed_full out (n + 1) 201 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((0 : Int)) (((@replace_Znth (Option Int)) (200) (((@Option.some Int) ((0 : Int)))) ((Znth (0 : Int) rows __default)))) (rows)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full a n prefix_lengths)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (ProducedRows prefix_lengths (i + 1) rows)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH4 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= 201)) (PreH9 : (CopyProgress prefix_lengths i j rows)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  “ (200 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 200) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows)) ,
  (charArray2.mixed_full out (n + 1) 201 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (j))))) ((Znth i rows __default)))) (rows)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (j))))) ((Znth i rows __default)))) (rows)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full a n prefix_lengths)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_14 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows)) ,
  (charArray2.mixed_full out (n + 1) 201 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (j))))) ((Znth i rows __default)))) (rows)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (j))))) ((Znth i rows __default)))) (rows)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full a n prefix_lengths)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (PreH1 : (j <= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_16 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (PreH1 : (j <= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_17 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH4 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (k = (Znth i prefix_lengths (0 : Int)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= 50)) (PreH10 : (CopyProgress prefix_lengths i 201 rows)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_18 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH4 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (k = (Znth i prefix_lengths (0 : Int)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= 50)) (PreH10 : (CopyProgress prefix_lengths i 201 rows)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (k : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH4 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (k = (Znth i prefix_lengths (0 : Int)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= 50)) (PreH10 : (CopyProgress prefix_lengths i 201 rows)) ,
  (charArray2.mixed_full out (n + 1) 201 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full a n prefix_lengths)
|--
  “ (97 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 97) ”

noncomputable def solver_safety_wit_20 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (k : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k)) = 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths (0 : Int)))) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows)) ,
  (charArray2.mixed_full out (n + 1) 201 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full a n prefix_lengths)
|--
  “ (98 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 98) ”

noncomputable def solver_safety_wit_21 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (k : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k)) ≠ 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths (0 : Int)))) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows)) ,
  (charArray2.mixed_full out (n + 1) 201 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full a n prefix_lengths)
|--
  “ (97 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 97) ”

noncomputable def solver_safety_wit_22 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (k : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k)) = 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths (0 : Int)))) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows)) ,
  (charArray2.mixed_full out (n + 1) 201 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (98))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n prefix_lengths)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_23 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (k : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k)) = 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths (0 : Int)))) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows)) ,
  (charArray2.mixed_full out (n + 1) 201 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (98))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n prefix_lengths)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (k : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k)) ≠ 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths (0 : Int)))) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows)) ,
  (charArray2.mixed_full out (n + 1) 201 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (97))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n prefix_lengths)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_25 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (k : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k)) ≠ 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths (0 : Int)))) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows)) ,
  (charArray2.mixed_full out (n + 1) 201 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (97))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n prefix_lengths)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50)))) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) ,
  (intArray.full a n prefix_lengths)
  ** (charArray2.undef_full out (n + 1) 201)
|--
  EX rows : (List (List (Option Int))),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (prefix_lengths))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 200) ” &&
  “ (InitialRowProgress n (0 : Int) rows) ”
  &&  (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
) ∨
(
forall (prefix_lengths : (List Int)) (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50)))) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) ,
  (charArray2.undef_full out (n + 1) 201)
|--
  EX rows : (List (List (Option Int))),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (prefix_lengths))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 200) ” &&
  “ (InitialRowProgress n (0 : Int) rows) ”
  &&  (charArray2.mixed_full out (n + 1) 201 rows)
)

noncomputable def solver_entail_wit_2 : Prop :=
  (
forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j < 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows)) ,
  (charArray2.mixed_full out (n + 1) 201 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((0 : Int)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (97))) ((Znth (0 : Int) rows __default)))) (rows)))
  ** (intArray.full a n prefix_lengths)
|--
  EX rows_2 : (List (List (Option Int))),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (prefix_lengths))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= 200) ” &&
  “ (InitialRowProgress n (j + 1) rows_2) ”
  &&  (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows_2)
) ∨
(
forall (prefix_lengths : (List Int)) (n : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j < 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows)) ,
  TT && emp 
|--
  “ (InitialRowProgress n (j + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((0 : Int)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (97))) ((Znth (0 : Int) rows __default)))) (rows))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 : Prop :=
  forall (prefix_lengths : (List Int)) (n : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j < 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows)) ,
  (InitialRowProgress n (j + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((0 : Int)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (97))) ((Znth (0 : Int) rows __default)))) (rows)))

noncomputable def solver_entail_wit_3 : Prop :=
  (
forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j >= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows)) ,
  (charArray2.mixed_full out (n + 1) 201 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((0 : Int)) (((@replace_Znth (Option Int)) (200) (((@Option.some Int) ((0 : Int)))) ((Znth (0 : Int) rows __default)))) (rows)))
  ** (intArray.full a n prefix_lengths)
|--
  EX rows_2 : (List (List (Option Int))),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (prefix_lengths))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (ProducedRows prefix_lengths ((0 : Int) + 1) rows_2) ”
  &&  (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows_2)
) ∨
(
forall (prefix_lengths : (List Int)) (n : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j >= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows)) ,
  TT && emp 
|--
  “ (ProducedRows prefix_lengths ((0 : Int) + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((0 : Int)) (((@replace_Znth (Option Int)) (200) (((@Option.some Int) ((0 : Int)))) ((Znth (0 : Int) rows __default)))) (rows))) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 : Prop :=
  forall (prefix_lengths : (List Int)) (n : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j >= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows)) ,
  (ProducedRows prefix_lengths ((0 : Int) + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((0 : Int)) (((@replace_Znth (Option Int)) (200) (((@Option.some Int) ((0 : Int)))) ((Znth (0 : Int) rows __default)))) (rows)))

noncomputable def solver_entail_wit_4 : Prop :=
  (
forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (ProducedRows prefix_lengths (i + 1) rows)) ,
  (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  EX rows_2 : (List (List (Option Int))),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (prefix_lengths))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 201) ” &&
  “ (CopyProgress prefix_lengths i (0 : Int) rows_2) ”
  &&  (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows_2)
) ∨
(
forall (prefix_lengths : (List Int)) (n : Int) (rows : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (ProducedRows prefix_lengths (i + 1) rows)) ,
  TT && emp 
|--
  “ (CopyProgress prefix_lengths i (0 : Int) rows) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 : Prop :=
  forall (prefix_lengths : (List Int)) (n : Int) (rows : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (ProducedRows prefix_lengths (i + 1) rows)) ,
  (CopyProgress prefix_lengths i (0 : Int) rows)

noncomputable def solver_entail_wit_5 : Prop :=
  (
forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows)) ,
  (charArray2.mixed_full out (n + 1) 201 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (j))))) ((Znth i rows __default)))) (rows)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (j))))) ((Znth i rows __default)))) (rows)))))
  ** (intArray.full a n prefix_lengths)
|--
  EX rows_2 : (List (List (Option Int))),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (prefix_lengths))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= 201) ” &&
  “ (CopyProgress prefix_lengths i (j + 1) rows_2) ”
  &&  (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows_2)
) ∨
(
forall (prefix_lengths : (List Int)) (n : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows)) ,
  TT && emp 
|--
  “ (CopyProgress prefix_lengths i (j + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (j))))) ((Znth i rows __default)))) (rows)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (j))))) ((Znth i rows __default)))) (rows))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 : Prop :=
  forall (prefix_lengths : (List Int)) (n : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows)) ,
  (CopyProgress prefix_lengths i (j + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (j))))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (j))))) ((Znth i rows __default)))) (rows)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (j))))) ((Znth i rows __default)))) (rows)))))

noncomputable def solver_entail_wit_6 : Prop :=
  (
forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (PreH1 : (j > 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows)) ,
  (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  EX rows_2 : (List (List (Option Int))),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (prefix_lengths))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i prefix_lengths (0 : Int)) = (Znth i prefix_lengths (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ” &&
  “ ((Znth i prefix_lengths (0 : Int)) <= 50) ” &&
  “ (CopyProgress prefix_lengths i 201 rows_2) ”
  &&  (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows_2)
) ∨
(
forall (prefix_lengths : (List Int)) (n : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (PreH1 : (j > 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows)) ,
  TT && emp 
|--
  “ (CopyProgress prefix_lengths i 201 rows) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 : Prop :=
  forall (prefix_lengths : (List Int)) (n : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (PreH1 : (j > 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows)) ,
  (CopyProgress prefix_lengths i 201 rows)

noncomputable def solver_entail_wit_7_1 : Prop :=
  (
forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (k : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k)) = 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths (0 : Int)))) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows)) ,
  (charArray2.mixed_full out (n + 1) 201 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (98))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)))))
  ** (intArray.full a n prefix_lengths)
|--
  EX rows_2 : (List (List (Option Int))),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (prefix_lengths))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (ProducedRows prefix_lengths ((i + 1) + 1) rows_2) ”
  &&  (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows_2)
) ∨
(
forall (prefix_lengths : (List Int)) (n : Int) (rows : (List (List (Option Int)))) (i : Int) (k : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k)) = 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths (0 : Int)))) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows)) ,
  TT && emp 
|--
  “ (ProducedRows prefix_lengths ((i + 1) + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (98))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_1_split_goal_1 : Prop :=
  forall (prefix_lengths : (List Int)) (n : Int) (rows : (List (List (Option Int)))) (i : Int) (k : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k)) = 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths (0 : Int)))) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows)) ,
  (ProducedRows prefix_lengths ((i + 1) + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (98))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)))))

noncomputable def solver_entail_wit_7_2 : Prop :=
  (
forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (k : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k)) ≠ 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths (0 : Int)))) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows)) ,
  (charArray2.mixed_full out (n + 1) 201 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (97))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)))))
  ** (intArray.full a n prefix_lengths)
|--
  EX rows_2 : (List (List (Option Int))),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (prefix_lengths))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (ProducedRows prefix_lengths ((i + 1) + 1) rows_2) ”
  &&  (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows_2)
) ∨
(
forall (prefix_lengths : (List Int)) (n : Int) (rows : (List (List (Option Int)))) (i : Int) (k : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k)) ≠ 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths (0 : Int)))) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows)) ,
  TT && emp 
|--
  “ (ProducedRows prefix_lengths ((i + 1) + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (97))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_2_split_goal_1 : Prop :=
  forall (prefix_lengths : (List Int)) (n : Int) (rows : (List (List (Option Int)))) (i : Int) (k : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k)) ≠ 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths (0 : Int)))) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows)) ,
  (ProducedRows prefix_lengths ((i + 1) + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((i + 1)) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (97))) ((Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)))))

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (ProducedRows prefix_lengths (i + 1) rows)) ,
  (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  EX out_spec : (List (List Int)), EX out_rows : (List (List Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P025_1384A_common_prefixes_lib.Spec  prefix_lengths out_spec) ” &&
  “ (((@Zlength (List Int)) (out_spec)) = (n + 1)) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < (n + 1))) -> (((@Zlength Int) ((Znth i_2 out_spec __default))) = 200)) ” &&
  “ (((@Zlength (List Int)) (out_rows)) = (n + 1)) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < (n + 1))) -> ((Znth i_2 out_rows __default) = ((Znth i_2 out_spec __default) ++ ((0 : Int) :: (@List.nil Int))))) ”
  &&  (intArray.full a n prefix_lengths)
  ** (charArray2.full out (n + 1) 201 out_rows)
) ∨
(
forall (prefix_lengths : (List Int)) (n : Int) (rows : (List (List (Option Int)))) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (ProducedRows prefix_lengths (i + 1) rows)) ,
  TT && emp 
|--
  EX out_spec : (List (List Int)), EX out_rows : (List (List Int)),
  “ (rows = ( SimpleC.EE.LLM_bench.Codeforces.Array2.some_rows  (out_rows))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P025_1384A_common_prefixes_lib.Spec  prefix_lengths out_spec) ” &&
  “ (((@Zlength (List Int)) (out_spec)) = (((@Zlength Int) (prefix_lengths)) + 1)) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < (((@Zlength Int) (prefix_lengths)) + 1))) -> (((@Zlength Int) ((Znth i_2 out_spec __default))) = 200)) ” &&
  “ (((@Zlength (List Int)) (out_rows)) = (((@Zlength Int) (prefix_lengths)) + 1)) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < (((@Zlength Int) (prefix_lengths)) + 1))) -> ((Znth i_2 out_rows __default) = ((Znth i_2 out_spec __default) ++ ((0 : Int) :: (@List.nil Int))))) ”
  &&  emp
)

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j < 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows)) ,
  (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  “ (j < 200) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (prefix_lengths))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= 200) ” &&
  “ (InitialRowProgress n j rows) ”
  &&  ((((out + ((0 : Int) * (sizeof(CHAR) * 201))) + (j * sizeof(CHAR)))) # Char |->_)
  ** (charArray.mixed_missing_i (out + ((0 : Int) * (sizeof(CHAR) * 201))) j (0 : Int) 201 (Znth (0 : Int) rows __default))
  ** (charArray2.mixed_missing_i out (0 : Int) (0 : Int) (n + 1) 201 rows)
  ** (intArray.full a n prefix_lengths)

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j >= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= 200)) (PreH8 : (InitialRowProgress n j rows)) ,
  (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  “ (j >= 200) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (prefix_lengths))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i prefix_lengths (0 : Int))) ∧ ((Znth i prefix_lengths (0 : Int)) <= 50))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= 200) ” &&
  “ (InitialRowProgress n j rows) ”
  &&  ((((out + ((0 : Int) * (sizeof(CHAR) * 201))) + (200 * sizeof(CHAR)))) # Char |->_)
  ** (charArray.mixed_missing_i (out + ((0 : Int) * (sizeof(CHAR) * 201))) 200 (0 : Int) 201 (Znth (0 : Int) rows __default))
  ** (charArray2.mixed_missing_i out (0 : Int) (0 : Int) (n + 1) 201 rows)
  ** (intArray.full a n prefix_lengths)

noncomputable def solver_partial_solve_wit_3_pure : Prop :=
  (
forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth i rows __default) j) ”
) ∨
(
forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (j >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j <= 200)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= 201)) (PreH16 : (CopyProgress prefix_lengths i j rows)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth i rows __default) j) ”
)

noncomputable def solver_partial_solve_wit_3_pure_split_goal_1 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (j >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j <= 200)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH11 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= j)) (PreH15 : (j <= 201)) (PreH16 : (CopyProgress prefix_lengths i j rows)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth i rows __default) j) ”

noncomputable def solver_partial_solve_wit_3_aux : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows)) ,
  (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  “ (j <= 200) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (prefix_lengths))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= 201) ” &&
  “ (CopyProgress prefix_lengths i j rows) ”
  &&  ((((out + (i * (sizeof(CHAR) * 201))) + (j * sizeof(CHAR)))) # Char |-> (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (j))))
  ** (charArray.mixed_missing_i (out + (i * (sizeof(CHAR) * 201))) j (0 : Int) 201 (Znth i rows __default))
  ** (charArray2.mixed_missing_i out i (0 : Int) (n + 1) 201 rows)
  ** (intArray.full a n prefix_lengths)

noncomputable def solver_partial_solve_wit_3 : Prop := solver_partial_solve_wit_3_pure -> solver_partial_solve_wit_3_aux

noncomputable def solver_partial_solve_wit_4 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (j <= 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows)) ,
  (charArray2.mixed_full out (n + 1) 201 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (j))))) ((Znth i rows __default)))) (rows)))
  ** (intArray.full a n prefix_lengths)
|--
  “ (j <= 200) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (prefix_lengths))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= 201) ” &&
  “ (CopyProgress prefix_lengths i j rows) ”
  &&  ((((out + ((i + 1) * (sizeof(CHAR) * 201))) + (j * sizeof(CHAR)))) # Char |->_)
  ** (charArray.mixed_missing_i (out + ((i + 1) * (sizeof(CHAR) * 201))) j (0 : Int) 201 (Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (j))))) ((Znth i rows __default)))) (rows)) __default))
  ** (charArray2.mixed_missing_i out (i + 1) (0 : Int) (n + 1) 201 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (j))))) ((Znth i rows __default)))) (rows)))
  ** (intArray.full a n prefix_lengths)

noncomputable def solver_partial_solve_wit_5 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (j : Int) ,
forall (PreH1 : (j > 200)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= 201)) (PreH10 : (CopyProgress prefix_lengths i j rows)) ,
  (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  “ (j > 200) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (prefix_lengths))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= 201) ” &&
  “ (CopyProgress prefix_lengths i j rows) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i prefix_lengths (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)

noncomputable def solver_partial_solve_wit_6_pure : Prop :=
  (
forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (k : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH4 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (k = (Znth i prefix_lengths (0 : Int)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= 50)) (PreH10 : (CopyProgress prefix_lengths i 201 rows)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth i rows __default) k) ”
) ∨
(
forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (k : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (k <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (k = (Znth i prefix_lengths (0 : Int)))) (PreH14 : ((0 : Int) <= k)) (PreH15 : (k <= 50)) (PreH16 : (CopyProgress prefix_lengths i 201 rows)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth i rows __default) k) ”
)

noncomputable def solver_partial_solve_wit_6_pure_split_goal_1 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (k : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (k <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH10 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (k = (Znth i prefix_lengths (0 : Int)))) (PreH14 : ((0 : Int) <= k)) (PreH15 : (k <= 50)) (PreH16 : (CopyProgress prefix_lengths i 201 rows)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth i rows __default) k) ”

noncomputable def solver_partial_solve_wit_6_aux : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (k : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH4 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < n)) (PreH7 : (k = (Znth i prefix_lengths (0 : Int)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= 50)) (PreH10 : (CopyProgress prefix_lengths i 201 rows)) ,
  (intArray.full a n prefix_lengths)
  ** (charArray2.mixed_full out (n + 1) 201 rows)
|--
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (prefix_lengths))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (k = (Znth i prefix_lengths (0 : Int))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 50) ” &&
  “ (CopyProgress prefix_lengths i 201 rows) ”
  &&  ((((out + (i * (sizeof(CHAR) * 201))) + (k * sizeof(CHAR)))) # Char |-> (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))
  ** (charArray.mixed_missing_i (out + (i * (sizeof(CHAR) * 201))) k (0 : Int) 201 (Znth i rows __default))
  ** (charArray2.mixed_missing_i out i (0 : Int) (n + 1) 201 rows)
  ** (intArray.full a n prefix_lengths)

noncomputable def solver_partial_solve_wit_6 : Prop := solver_partial_solve_wit_6_pure -> solver_partial_solve_wit_6_aux

noncomputable def solver_partial_solve_wit_7 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (k : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k)) = 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths (0 : Int)))) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows)) ,
  (charArray2.mixed_full out (n + 1) 201 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)))
  ** (intArray.full a n prefix_lengths)
|--
  “ (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k)) = 97) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (prefix_lengths))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (k = (Znth i prefix_lengths (0 : Int))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 50) ” &&
  “ (CopyProgress prefix_lengths i 201 rows) ”
  &&  ((((out + ((i + 1) * (sizeof(CHAR) * 201))) + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.mixed_missing_i (out + ((i + 1) * (sizeof(CHAR) * 201))) k (0 : Int) 201 (Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)) __default))
  ** (charArray2.mixed_missing_i out (i + 1) (0 : Int) (n + 1) 201 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)))
  ** (intArray.full a n prefix_lengths)

noncomputable def solver_partial_solve_wit_8 : Prop :=
  forall (prefix_lengths : (List Int)) (a : Int) (n : Int) (out : Int) (rows : (List (List (Option Int)))) (i : Int) (k : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k)) ≠ 97)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (prefix_lengths)))) (PreH5 : forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (k = (Znth i prefix_lengths (0 : Int)))) (PreH9 : ((0 : Int) <= k)) (PreH10 : (k <= 50)) (PreH11 : (CopyProgress prefix_lengths i 201 rows)) ,
  (charArray2.mixed_full out (n + 1) 201 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)))
  ** (intArray.full a n prefix_lengths)
|--
  “ (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k)) ≠ 97) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (prefix_lengths))) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r < n)) -> (((0 : Int) <= (Znth r prefix_lengths (0 : Int))) ∧ ((Znth r prefix_lengths (0 : Int)) <= 50))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (k = (Znth i prefix_lengths (0 : Int))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= 50) ” &&
  “ (CopyProgress prefix_lengths i 201 rows) ”
  &&  ((((out + ((i + 1) * (sizeof(CHAR) * 201))) + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.mixed_missing_i (out + ((i + 1) * (sizeof(CHAR) * 201))) k (0 : Int) 201 (Znth (i + 1) ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)) __default))
  ** (charArray2.mixed_missing_i out (i + 1) (0 : Int) (n + 1) 201 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (i) (((@replace_Znth (Option Int)) (k) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth i rows __default)) (k))))) ((Znth i rows __default)))) (rows)))
  ** (intArray.full a n prefix_lengths)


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
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7
  proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2 : solver_entail_wit_2
  proof_of_solver_entail_wit_3 : solver_entail_wit_3
  proof_of_solver_entail_wit_4 : solver_entail_wit_4
  proof_of_solver_entail_wit_5 : solver_entail_wit_5
  proof_of_solver_entail_wit_6 : solver_entail_wit_6
  proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1
  proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2
  proof_of_solver_return_wit_1 : solver_return_wit_1
  proof_of_solver_partial_solve_wit_3_pure : solver_partial_solve_wit_3_pure
  proof_of_solver_partial_solve_wit_6_pure : solver_partial_solve_wit_6_pure

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P025_1384A_common_prefixes_goal
