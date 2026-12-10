import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P017_753A_santa_claus_and_candies_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P017_753A_santa_claus_and_candies_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P017_753A_santa_claus_and_candies_lib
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
  forall (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) ,
  ((( &( "k" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.undef_full out n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) ,
  ((( &( "used" ) )) # Int64 |->_)
  ** ((( &( "k" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.undef_full out n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (n : Int) (out : Int) (k : Int) (used : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= k)) (PreH4 : (k <= n)) (PreH5 : (used = (triangular (k)))) (PreH6 : ((0 : Int) <= used)) (PreH7 : (used <= n)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "used" ) )) # Int64 |-> (used))
  ** (intArray.undef_full out n)
|--
  “ ((used + (k + 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (used + (k + 1))) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (n : Int) (out : Int) (k : Int) (used : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= k)) (PreH4 : (k <= n)) (PreH5 : (used = (triangular (k)))) (PreH6 : ((0 : Int) <= used)) (PreH7 : (used <= n)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "used" ) )) # Int64 |-> (used))
  ** (intArray.undef_full out n)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (n : Int) (out : Int) (k : Int) (used : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= k)) (PreH4 : (k <= n)) (PreH5 : (used = (triangular (k)))) (PreH6 : ((0 : Int) <= used)) (PreH7 : (used <= n)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "used" ) )) # Int64 |-> (used))
  ** (intArray.undef_full out n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (n : Int) (out : Int) (k : Int) (used : Int) ,
forall (PreH1 : ((used + (k + 1)) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "used" ) )) # Int64 |-> (used))
  ** (intArray.undef_full out n)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (n : Int) (out : Int) (k : Int) (used : Int) ,
forall (PreH1 : ((used + (k + 1)) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "used" ) )) # Int64 |-> (used))
  ** (intArray.undef_full out n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (n : Int) (out : Int) (k : Int) (used : Int) ,
forall (PreH1 : ((used + (k + 1)) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** ((( &( "used" ) )) # Int64 |-> (used))
  ** (intArray.undef_full out n)
|--
  “ ((used + (k + 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (used + (k + 1))) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (n : Int) (out : Int) (k : Int) (used : Int) ,
forall (PreH1 : ((used + (k + 1)) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "used" ) )) # Int64 |-> (used))
  ** (intArray.undef_full out n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (n : Int) (out : Int) (written : (List Int)) (k : Int) (used : Int) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written)) ,
  (intArray.seg out (0 : Int) (i + 1) (written ++ ((i + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg out (i + 1) n)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "used" ) )) # Int64 |-> (used))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (n : Int) (out : Int) (written : (List Int)) (k : Int) (used : Int) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written)) ,
  (intArray.seg out (0 : Int) (i + 1) (written ++ ((i + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg out (i + 1) n)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "used" ) )) # Int64 |-> (used))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (n : Int) (out : Int) (written : (List Int)) (k : Int) (used : Int) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "used" ) )) # Int64 |-> (used))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg out (0 : Int) i written)
  ** (intArray.undef_seg out i n)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (n : Int) (out : Int) (written : (List Int)) (k : Int) (used : Int) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "used" ) )) # Int64 |-> (used))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg out (0 : Int) i written)
  ** (intArray.undef_seg out i n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 : Prop :=
  forall (n : Int) (out : Int) (written : (List Int)) (k : Int) (used : Int) (i : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "used" ) )) # Int64 |-> (used))
  ** (intArray.seg out (0 : Int) i written)
  ** (intArray.undef_seg out i n)
|--
  “ ((k - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k - 1)) ”

noncomputable def solver_safety_wit_15 : Prop :=
  forall (n : Int) (out : Int) (written : (List Int)) (k : Int) (used : Int) (i : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "used" ) )) # Int64 |-> (used))
  ** (intArray.seg out (0 : Int) i written)
  ** (intArray.undef_seg out i n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 : Prop :=
  (
forall (n : Int) (out : Int) (written : (List Int)) (k : Int) (used : Int) (i : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written)) ,
  (intArray.seg out (0 : Int) i written)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "used" ) )) # Int64 |-> (used))
  ** (intArray.undef_seg out i n)
|--
  “ (((Znth ((k - 1) - (0 : Int)) written (0 : Int)) + (n - used)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((k - 1) - (0 : Int)) written (0 : Int)) + (n - used))) ”
) ∨
(
forall (n : Int) (out : Int) (written : (List Int)) (k : Int) (used : Int) (i : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written)) ,
  (intArray.seg out (0 : Int) i written)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "used" ) )) # Int64 |-> (used))
  ** (intArray.undef_seg out i n)
|--
  “ (((Znth ((k - 1) - (0 : Int)) written (0 : Int)) + (n - used)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((k - 1) - (0 : Int)) written (0 : Int)) + (n - used))) ”
)

noncomputable def solver_safety_wit_16_split_goal_1 : Prop :=
  forall (n : Int) (out : Int) (written : (List Int)) (k : Int) (used : Int) (i : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written)) ,
  (intArray.seg out (0 : Int) i written)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "used" ) )) # Int64 |-> (used))
  ** (intArray.undef_seg out i n)
|--
  “ (((Znth ((k - 1) - (0 : Int)) written (0 : Int)) + (n - used)) <= INT_MAX) ”

noncomputable def solver_safety_wit_16_split_goal_2 : Prop :=
  forall (n : Int) (out : Int) (written : (List Int)) (k : Int) (used : Int) (i : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written)) ,
  (intArray.seg out (0 : Int) i written)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "used" ) )) # Int64 |-> (used))
  ** (intArray.undef_seg out i n)
|--
  “ ((INT_MIN) <= ((Znth ((k - 1) - (0 : Int)) written (0 : Int)) + (n - used))) ”

noncomputable def solver_safety_wit_17 : Prop :=
  forall (n : Int) (out : Int) (written : (List Int)) (k : Int) (used : Int) (i : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written)) ,
  (intArray.seg out (0 : Int) i written)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "used" ) )) # Int64 |-> (used))
  ** (intArray.undef_seg out i n)
|--
  “ ((n - used) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (n - used)) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (n : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) ,
  (intArray.undef_full out n)
|--
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = (triangular ((0 : Int)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ”
  &&  (intArray.undef_full out n)
) ∨
(
forall (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) ,
  TT && emp 
|--
  “ ((0 : Int) = (triangular ((0 : Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) ,
  ((0 : Int) = (triangular ((0 : Int))))

noncomputable def solver_entail_wit_2 : Prop :=
  (
forall (n : Int) (out : Int) (k : Int) (used : Int) ,
forall (PreH1 : ((used + (k + 1)) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) ,
  (intArray.undef_full out n)
|--
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= (k + 1)) ” &&
  “ ((k + 1) <= n) ” &&
  “ ((used + (k + 1)) = (triangular ((k + 1)))) ” &&
  “ ((0 : Int) <= (used + (k + 1))) ” &&
  “ ((used + (k + 1)) <= n) ”
  &&  (intArray.undef_full out n)
) ∨
(
forall (n : Int) (k : Int) (used : Int) ,
forall (PreH1 : ((used + (k + 1)) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) ,
  TT && emp 
|--
  “ ((used + (k + 1)) = (triangular ((k + 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 : Prop :=
  forall (n : Int) (k : Int) (used : Int) ,
forall (PreH1 : ((used + (k + 1)) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) ,
  ((used + (k + 1)) = (triangular ((k + 1))))

noncomputable def solver_entail_wit_3 : Prop :=
  (
forall (n : Int) (out : Int) (k : Int) (used : Int) ,
forall (PreH1 : ((used + (k + 1)) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) ,
  (intArray.undef_full out n)
|--
  EX written : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (used = (triangular (k))) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= n) ” &&
  “ (n < (used + (k + 1))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (CandyPrefix (0 : Int) written) ”
  &&  (intArray.seg out (0 : Int) (0 : Int) written)
  ** (intArray.undef_seg out (0 : Int) n)
) ∨
(
forall (n : Int) (k : Int) (used : Int) ,
forall (PreH1 : ((used + (k + 1)) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) ,
  TT && emp 
|--
  “ (CandyPrefix (0 : Int) (@List.nil Int)) ” &&
  “ (1 <= k) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 : Prop :=
  forall (n : Int) (k : Int) (used : Int) ,
forall (PreH1 : ((used + (k + 1)) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) ,
  (CandyPrefix (0 : Int) (@List.nil Int))

noncomputable def solver_entail_wit_3_split_goal_2 : Prop :=
  forall (n : Int) (k : Int) (used : Int) ,
forall (PreH1 : ((used + (k + 1)) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) ,
  (1 <= k)

noncomputable def solver_entail_wit_4 : Prop :=
  (
forall (n : Int) (out : Int) (written : (List Int)) (k : Int) (used : Int) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written)) ,
  (intArray.seg out (0 : Int) (i + 1) (written ++ ((i + 1) :: (@List.nil Int))))
  ** (intArray.undef_seg out (i + 1) n)
|--
  EX written_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (used = (triangular (k))) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= n) ” &&
  “ (n < (used + (k + 1))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= k) ” &&
  “ (CandyPrefix (i + 1) written_2) ”
  &&  (intArray.seg out (0 : Int) (i + 1) written_2)
  ** (intArray.undef_seg out (i + 1) n)
) ∨
(
forall (n : Int) (written : (List Int)) (k : Int) (used : Int) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written)) ,
  TT && emp 
|--
  “ (CandyPrefix (i + 1) (written ++ ((i + 1) :: (@List.nil Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 : Prop :=
  forall (n : Int) (written : (List Int)) (k : Int) (used : Int) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written)) ,
  (CandyPrefix (i + 1) (written ++ ((i + 1) :: (@List.nil Int))))

noncomputable def solver_entail_wit_5 : Prop :=
  (
forall (n : Int) (out : Int) (written : (List Int)) (k : Int) (used : Int) (i : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written)) ,
  (intArray.full out i ((@replace_Znth Int) ((k - 1)) (((Znth ((k - 1) - (0 : Int)) written (0 : Int)) + (n - used))) (written)))
  ** (intArray.undef_seg out i n)
|--
  EX out_spec : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (used = (triangular (k))) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= n) ” &&
  “ (n < (used + (k + 1))) ” &&
  “ (GreedyCandyPlan n k out_spec) ” &&
  “ (Spec n out_spec) ”
  &&  (intArray.full out k out_spec)
  ** (intArray.undef_seg out k n)
) ∨
(
forall (n : Int) (out : Int) (written : (List Int)) (k : Int) (used : Int) (i : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written)) ,
  (intArray.full out i ((@replace_Znth Int) ((k - 1)) (((Znth ((k - 1) - (0 : Int)) written (0 : Int)) + (n - used))) (written)))
|--
  EX out_spec : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (used = (triangular (k))) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= n) ” &&
  “ (n < (used + (k + 1))) ” &&
  “ (GreedyCandyPlan n k out_spec) ” &&
  “ (Spec n out_spec) ”
  &&  (intArray.full out k out_spec)
)

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (n : Int) (out : Int) (out_spec : (List Int)) (k : Int) (used : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (used = (triangular (k)))) (PreH6 : ((0 : Int) <= used)) (PreH7 : (used <= n)) (PreH8 : (n < (used + (k + 1)))) (PreH9 : (GreedyCandyPlan n k out_spec)) (PreH10 : (Spec n out_spec)) ,
  (intArray.full out k out_spec)
  ** (intArray.undef_seg out k n)
|--
  EX out_spec_2 : (List Int),
  “ (Spec n out_spec_2) ” &&
  “ (k = ((@Zlength Int) (out_spec_2))) ”
  &&  (intArray.full out ((@Zlength Int) (out_spec_2)) out_spec_2)
  ** (intArray.undef_seg out ((@Zlength Int) (out_spec_2)) n)
) ∨
(
forall (n : Int) (out : Int) (out_spec : (List Int)) (k : Int) (used : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (used = (triangular (k)))) (PreH6 : ((0 : Int) <= used)) (PreH7 : (used <= n)) (PreH8 : (n < (used + (k + 1)))) (PreH9 : (GreedyCandyPlan n k out_spec)) (PreH10 : (Spec n out_spec)) ,
  (intArray.full out k out_spec)
  ** (intArray.undef_seg out k n)
|--
  EX out_spec_2 : (List Int),
  “ (Spec n out_spec_2) ” &&
  “ (k = ((@Zlength Int) (out_spec_2))) ”
  &&  (intArray.full out ((@Zlength Int) (out_spec_2)) out_spec_2)
  ** (intArray.undef_seg out ((@Zlength Int) (out_spec_2)) n)
)

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (n : Int) (out : Int) (written : (List Int)) (k : Int) (used : Int) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written)) ,
  (intArray.seg out (0 : Int) i written)
  ** (intArray.undef_seg out i n)
|--
  “ (i < k) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (used = (triangular (k))) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= n) ” &&
  “ (n < (used + (k + 1))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= k) ” &&
  “ (CandyPrefix i written) ”
  &&  (((out + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg out (i + 1) n)
  ** (intArray.seg out (0 : Int) i written)

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (n : Int) (out : Int) (written : (List Int)) (k : Int) (used : Int) (i : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written)) ,
  (intArray.seg out (0 : Int) i written)
  ** (intArray.undef_seg out i n)
|--
  “ (i >= k) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (used = (triangular (k))) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= n) ” &&
  “ (n < (used + (k + 1))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= k) ” &&
  “ (CandyPrefix i written) ”
  &&  (((out + ((k - 1) * sizeof(INT)))) # Int |-> ((Znth ((k - 1) - (0 : Int)) written (0 : Int))))
  ** (intArray.missing_i out (k - 1) (0 : Int) i written)
  ** (intArray.undef_seg out i n)

noncomputable def solver_partial_solve_wit_3 : Prop :=
  forall (n : Int) (out : Int) (written : (List Int)) (k : Int) (used : Int) (i : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (used = (triangular (k)))) (PreH7 : ((0 : Int) <= used)) (PreH8 : (used <= n)) (PreH9 : (n < (used + (k + 1)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= k)) (PreH12 : (CandyPrefix i written)) ,
  (intArray.seg out (0 : Int) i written)
  ** (intArray.undef_seg out i n)
|--
  “ (i >= k) ” &&
  “ (1 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (used = (triangular (k))) ” &&
  “ ((0 : Int) <= used) ” &&
  “ (used <= n) ” &&
  “ (n < (used + (k + 1))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= k) ” &&
  “ (CandyPrefix i written) ”
  &&  (((out + ((k - 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i out (k - 1) (0 : Int) i written)
  ** (intArray.undef_seg out i n)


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
  proof_of_solver_safety_wit_17 : solver_safety_wit_17
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3
  proof_of_solver_safety_wit_16 : solver_safety_wit_16
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2 : solver_entail_wit_2
  proof_of_solver_entail_wit_3 : solver_entail_wit_3
  proof_of_solver_entail_wit_4 : solver_entail_wit_4
  proof_of_solver_entail_wit_5 : solver_entail_wit_5
  proof_of_solver_return_wit_1 : solver_return_wit_1

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P017_753A_santa_claus_and_candies_goal
