import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_lib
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
  forall (start : (Int × Int)) (n : Int) (m : Int) (i : Int) (j : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int64 |-> (i))
  ** ((( &( "j" ) )) # Int64 |-> (j))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (int64Array.undef_full out 4)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (start : (Int × Int)) (n : Int) (m : Int) (i : Int) (j : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int64 |-> (i))
  ** ((( &( "j" ) )) # Int64 |-> (j))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (int64Array.undef_full out 4)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (start : (Int × Int)) (n : Int) (m : Int) (i : Int) (j : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)) ,
  (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
  ** (int64Array.undef_seg out 1 4)
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int64 |-> (i))
  ** ((( &( "j" ) )) # Int64 |-> (j))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (start : (Int × Int)) (n : Int) (m : Int) (i : Int) (j : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)) ,
  (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
  ** (int64Array.undef_seg out 1 4)
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int64 |-> (i))
  ** ((( &( "j" ) )) # Int64 |-> (j))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (start : (Int × Int)) (n : Int) (m : Int) (i : Int) (j : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)) ,
  (((out + (1 * sizeof(INT64)))) # Int64 |-> (1))
  ** (int64Array.undef_seg out (1 + 1) 4)
  ** (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int64 |-> (i))
  ** ((( &( "j" ) )) # Int64 |-> (j))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (start : (Int × Int)) (n : Int) (m : Int) (i : Int) (j : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)) ,
  (int64Array.undef_seg out ((1 + 1) + 1) 4)
  ** (((out + (2 * sizeof(INT64)))) # Int64 |-> (n))
  ** (((out + (1 * sizeof(INT64)))) # Int64 |-> (1))
  ** (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int64 |-> (i))
  ** ((( &( "j" ) )) # Int64 |-> (j))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (start : (Int × Int)) (n : Int) (m : Int) (i : Int) (j : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)) ,
  (int64Array.undef_seg out (((1 + 1) + 1) + 1) 4)
  ** (((out + (3 * sizeof(INT64)))) # Int64 |-> (m))
  ** (((out + (2 * sizeof(INT64)))) # Int64 |-> (n))
  ** (((out + (1 * sizeof(INT64)))) # Int64 |-> (1))
  ** (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
|--
  EX p : (Int × Int), EX q : (Int × Int),
  “ (Spec n m start p q) ”
  &&  (int64Array.full out 4 ((zpair_fst (p)) :: ((zpair_snd (p)) :: ((zpair_fst (q)) :: ((zpair_snd (q)) :: (@List.nil Int))))))
) ∨
(
forall (start : (Int × Int)) (n : Int) (m : Int) (i : Int) (j : Int) (out : Int) ,
forall (PreH1 : (1 <= 9223372036854775807)) (PreH2 : (n <= 9223372036854775807)) (PreH3 : (m <= 9223372036854775807)) (PreH4 : (1 >= (-9223372036854775808))) (PreH5 : (n >= (-9223372036854775808))) (PreH6 : (m >= (-9223372036854775808))) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000000000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000000000)) (PreH11 : (i = (zpair_fst (start)))) (PreH12 : (j = (zpair_snd (start)))) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= j)) (PreH16 : (j <= m)) ,
  (((out + (3 * sizeof(INT64)))) # Int64 |-> (m))
  ** (((out + (2 * sizeof(INT64)))) # Int64 |-> (n))
  ** (((out + (1 * sizeof(INT64)))) # Int64 |-> (1))
  ** (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
|--
  EX p : (Int × Int), EX q : (Int × Int),
  “ (Spec n m start p q) ”
  &&  (int64Array.full out 4 ((zpair_fst (p)) :: ((zpair_snd (p)) :: ((zpair_fst (q)) :: ((zpair_snd (q)) :: (@List.nil Int))))))
)

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (start : (Int × Int)) (n : Int) (m : Int) (i : Int) (j : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)) ,
  (int64Array.undef_full out 4)
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (i = (zpair_fst (start))) ” &&
  “ (j = (zpair_snd (start))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= m) ”
  &&  (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg out 1 4)

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (start : (Int × Int)) (n : Int) (m : Int) (i : Int) (j : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)) ,
  (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
  ** (int64Array.undef_seg out 1 4)
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (i = (zpair_fst (start))) ” &&
  “ (j = (zpair_snd (start))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= m) ”
  &&  (((out + (1 * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg out (1 + 1) 4)
  ** (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))

noncomputable def solver_partial_solve_wit_3 : Prop :=
  forall (start : (Int × Int)) (n : Int) (m : Int) (i : Int) (j : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)) ,
  (((out + (1 * sizeof(INT64)))) # Int64 |-> (1))
  ** (int64Array.undef_seg out (1 + 1) 4)
  ** (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (i = (zpair_fst (start))) ” &&
  “ (j = (zpair_snd (start))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= m) ”
  &&  (((out + (2 * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_missing_i out 2 (1 + 1) 4)
  ** (((out + (1 * sizeof(INT64)))) # Int64 |-> (1))
  ** (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))

noncomputable def solver_partial_solve_wit_4 : Prop :=
  forall (start : (Int × Int)) (n : Int) (m : Int) (i : Int) (j : Int) (out : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (i = (zpair_fst (start)))) (PreH6 : (j = (zpair_snd (start)))) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= m)) ,
  (int64Array.undef_seg out ((1 + 1) + 1) 4)
  ** (((out + (2 * sizeof(INT64)))) # Int64 |-> (n))
  ** (((out + (1 * sizeof(INT64)))) # Int64 |-> (1))
  ** (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
|--
  “ (1 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (i = (zpair_fst (start))) ” &&
  “ (j = (zpair_snd (start))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= m) ”
  &&  (((out + (3 * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_missing_i out 3 ((1 + 1) + 1) 4)
  ** (((out + (2 * sizeof(INT64)))) # Int64 |-> (n))
  ** (((out + (1 * sizeof(INT64)))) # Int64 |-> (1))
  ** (((out + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))


structure VC_Correct : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1
  proof_of_solver_safety_wit_2 : solver_safety_wit_2
  proof_of_solver_safety_wit_3 : solver_safety_wit_3
  proof_of_solver_safety_wit_4 : solver_safety_wit_4
  proof_of_solver_safety_wit_5 : solver_safety_wit_5
  proof_of_solver_safety_wit_6 : solver_safety_wit_6
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4
  proof_of_solver_return_wit_1 : solver_return_wit_1

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_goal
