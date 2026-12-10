import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open CF09P093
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
  forall (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  ((( &( "A" ) )) # Ptr |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ ((n + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 2)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  ((( &( "A" ) )) # Ptr |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  ((( &( "Q" ) )) # Ptr |->_)
  ** (int64Array.undef_full retval (n + 2))
  ** ((( &( "A" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ (((2 * n) + 4) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * n) + 4)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  ((( &( "Q" ) )) # Ptr |->_)
  ** (int64Array.undef_full retval (n + 2))
  ** ((( &( "A" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ ((2 * n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * n)) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  ((( &( "Q" ) )) # Ptr |->_)
  ** (int64Array.undef_full retval (n + 2))
  ** ((( &( "A" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  ((( &( "Q" ) )) # Ptr |->_)
  ** (int64Array.undef_full retval (n + 2))
  ** ((( &( "A" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (n : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  ((( &( "pow2" ) )) # Ptr |->_)
  ** (int64Array.undef_full retval_2 ((2 * n) + 4))
  ** ((( &( "Q" ) )) # Ptr |-> (retval_2))
  ** (int64Array.undef_full retval (n + 2))
  ** ((( &( "A" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ ((n + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 2)) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (n : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  ((( &( "pow2" ) )) # Ptr |->_)
  ** (int64Array.undef_full retval_2 ((2 * n) + 4))
  ** ((( &( "Q" ) )) # Ptr |-> (retval_2))
  ** (int64Array.undef_full retval (n + 2))
  ** ((( &( "A" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (n : Int) (m : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  ((( &( "Brow" ) )) # Ptr |->_)
  ** (int64Array.undef_full retval_3 (n + 2))
  ** ((( &( "pow2" ) )) # Ptr |-> (retval_3))
  ** (int64Array.undef_full retval_2 ((2 * n) + 4))
  ** ((( &( "Q" ) )) # Ptr |-> (retval_2))
  ** (int64Array.undef_full retval (n + 2))
  ** ((( &( "A" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ ((n + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 2)) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (n : Int) (m : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  ((( &( "Brow" ) )) # Ptr |->_)
  ** (int64Array.undef_full retval_3 (n + 2))
  ** ((( &( "pow2" ) )) # Ptr |-> (retval_3))
  ** (int64Array.undef_full retval_2 ((2 * n) + 4))
  ** ((( &( "Q" ) )) # Ptr |-> (retval_2))
  ** (int64Array.undef_full retval (n + 2))
  ** ((( &( "A" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (n : Int) (m : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  ((( &( "P" ) )) # Ptr |->_)
  ** (int64Array.undef_full retval_4 (n + 2))
  ** ((( &( "Brow" ) )) # Ptr |-> (retval_4))
  ** (int64Array.undef_full retval_3 (n + 2))
  ** ((( &( "pow2" ) )) # Ptr |-> (retval_3))
  ** (int64Array.undef_full retval_2 ((2 * n) + 4))
  ** ((( &( "Q" ) )) # Ptr |-> (retval_2))
  ** (int64Array.undef_full retval (n + 2))
  ** ((( &( "A" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ ((n + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 2)) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (n : Int) (m : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  ((( &( "P" ) )) # Ptr |->_)
  ** (int64Array.undef_full retval_4 (n + 2))
  ** ((( &( "Brow" ) )) # Ptr |-> (retval_4))
  ** (int64Array.undef_full retval_3 (n + 2))
  ** ((( &( "pow2" ) )) # Ptr |-> (retval_3))
  ** (int64Array.undef_full retval_2 ((2 * n) + 4))
  ** ((( &( "Q" ) )) # Ptr |-> (retval_2))
  ** (int64Array.undef_full retval (n + 2))
  ** ((( &( "A" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (n : Int) (m : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (int64Array.undef_full retval_5 (n + 2))
  ** ((( &( "P" ) )) # Ptr |-> (retval_5))
  ** (int64Array.undef_full retval_4 (n + 2))
  ** ((( &( "Brow" ) )) # Ptr |-> (retval_4))
  ** (int64Array.undef_full retval_3 (n + 2))
  ** ((( &( "pow2" ) )) # Ptr |-> (retval_3))
  ** (int64Array.undef_full retval_2 ((2 * n) + 4))
  ** ((( &( "Q" ) )) # Ptr |-> (retval_2))
  ** (int64Array.undef_full retval (n + 2))
  ** ((( &( "A" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_14 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (n + 2))) (PreH7 : (((@Zlength Int) (lA)) = i)) (PreH8 : (((@Zlength Int) (lBrow)) = i)) (PreH9 : (((@Zlength Int) (lP)) = i)) (PreH10 : (lA = (Zeros (i)))) (PreH11 : (lBrow = (Zeros (i)))) (PreH12 : (lP = (Zeros (i)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A i lA)
  ** (int64Array.undef_seg A i (n + 2))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow i lBrow)
  ** (int64Array.undef_seg Brow i (n + 2))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P i lP)
  ** (int64Array.undef_seg P i (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.undef_full Q ((2 * n) + 4))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  “ ((n + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 2)) ”

noncomputable def solver_safety_wit_15 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (n + 2))) (PreH7 : (((@Zlength Int) (lA)) = i)) (PreH8 : (((@Zlength Int) (lBrow)) = i)) (PreH9 : (((@Zlength Int) (lP)) = i)) (PreH10 : (lA = (Zeros (i)))) (PreH11 : (lBrow = (Zeros (i)))) (PreH12 : (lP = (Zeros (i)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A i lA)
  ** (int64Array.undef_seg A i (n + 2))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow i lBrow)
  ** (int64Array.undef_seg Brow i (n + 2))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P i lP)
  ** (int64Array.undef_seg P i (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.undef_full Q ((2 * n) + 4))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_16 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i < (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A i lA)
  ** (int64Array.undef_seg A i (n + 2))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow i lBrow)
  ** (int64Array.undef_seg Brow i (n + 2))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P i lP)
  ** (int64Array.undef_seg P i (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.undef_full Q ((2 * n) + 4))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_17 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i < (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  (int64Array.full A (i + 1) (lA ++ ((0 : Int) :: (@List.nil Int))))
  ** (int64Array.undef_seg A (i + 1) (n + 2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow i lBrow)
  ** (int64Array.undef_seg Brow i (n + 2))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P i lP)
  ** (int64Array.undef_seg P i (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.undef_full Q ((2 * n) + 4))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_18 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i < (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  (int64Array.full Brow (i + 1) (lBrow ++ ((0 : Int) :: (@List.nil Int))))
  ** (int64Array.undef_seg Brow (i + 1) (n + 2))
  ** (int64Array.full A (i + 1) (lA ++ ((0 : Int) :: (@List.nil Int))))
  ** (int64Array.undef_seg A (i + 1) (n + 2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P i lP)
  ** (int64Array.undef_seg P i (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.undef_full Q ((2 * n) + 4))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_19 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i < (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  (int64Array.full P (i + 1) (lP ++ ((0 : Int) :: (@List.nil Int))))
  ** (int64Array.undef_seg P (i + 1) (n + 2))
  ** (int64Array.full Brow (i + 1) (lBrow ++ ((0 : Int) :: (@List.nil Int))))
  ** (int64Array.undef_seg Brow (i + 1) (n + 2))
  ** (int64Array.full A (i + 1) (lA ++ ((0 : Int) :: (@List.nil Int))))
  ** (int64Array.undef_seg A (i + 1) (n + 2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.undef_full Q ((2 * n) + 4))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_20 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i < (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  (int64Array.full P (i + 1) (lP ++ ((0 : Int) :: (@List.nil Int))))
  ** (int64Array.undef_seg P (i + 1) (n + 2))
  ** (int64Array.full Brow (i + 1) (lBrow ++ ((0 : Int) :: (@List.nil Int))))
  ** (int64Array.undef_seg Brow (i + 1) (n + 2))
  ** (int64Array.full A (i + 1) (lA ++ ((0 : Int) :: (@List.nil Int))))
  ** (int64Array.undef_seg A (i + 1) (n + 2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.undef_full Q ((2 * n) + 4))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_21 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i >= (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A i lA)
  ** (int64Array.undef_seg A i (n + 2))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow i lBrow)
  ** (int64Array.undef_seg Brow i (n + 2))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P i lP)
  ** (int64Array.undef_seg P i (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.undef_full Q ((2 * n) + 4))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_22 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((2 * n) + 4))) (PreH7 : (((@Zlength Int) (lA)) = (n + 2))) (PreH8 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH9 : (((@Zlength Int) (lP)) = (n + 2))) (PreH10 : (lA = (Zeros ((n + 2))))) (PreH11 : (lBrow = (Zeros ((n + 2))))) (PreH12 : (lP = (Zeros ((n + 2))))) (PreH13 : (((@Zlength Int) (lQ)) = i)) (PreH14 : (lQ = (Zeros (i)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q i lQ)
  ** (int64Array.undef_seg Q i ((2 * n) + 4))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  “ (((2 * n) + 4) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * n) + 4)) ”

noncomputable def solver_safety_wit_23 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((2 * n) + 4))) (PreH7 : (((@Zlength Int) (lA)) = (n + 2))) (PreH8 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH9 : (((@Zlength Int) (lP)) = (n + 2))) (PreH10 : (lA = (Zeros ((n + 2))))) (PreH11 : (lBrow = (Zeros ((n + 2))))) (PreH12 : (lP = (Zeros ((n + 2))))) (PreH13 : (((@Zlength Int) (lQ)) = i)) (PreH14 : (lQ = (Zeros (i)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q i lQ)
  ** (int64Array.undef_seg Q i ((2 * n) + 4))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  “ ((2 * n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * n)) ”

noncomputable def solver_safety_wit_24 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((2 * n) + 4))) (PreH7 : (((@Zlength Int) (lA)) = (n + 2))) (PreH8 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH9 : (((@Zlength Int) (lP)) = (n + 2))) (PreH10 : (lA = (Zeros ((n + 2))))) (PreH11 : (lBrow = (Zeros ((n + 2))))) (PreH12 : (lP = (Zeros ((n + 2))))) (PreH13 : (((@Zlength Int) (lQ)) = i)) (PreH14 : (lQ = (Zeros (i)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q i lQ)
  ** (int64Array.undef_seg Q i ((2 * n) + 4))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_25 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((2 * n) + 4))) (PreH7 : (((@Zlength Int) (lA)) = (n + 2))) (PreH8 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH9 : (((@Zlength Int) (lP)) = (n + 2))) (PreH10 : (lA = (Zeros ((n + 2))))) (PreH11 : (lBrow = (Zeros ((n + 2))))) (PreH12 : (lP = (Zeros ((n + 2))))) (PreH13 : (((@Zlength Int) (lQ)) = i)) (PreH14 : (lQ = (Zeros (i)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q i lQ)
  ** (int64Array.undef_seg Q i ((2 * n) + 4))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def solver_safety_wit_26 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i < ((2 * n) + 4))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((2 * n) + 4))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))) ,
  (int64Array.full Q (i + 1) (lQ ++ ((0 : Int) :: (@List.nil Int))))
  ** (int64Array.undef_seg Q (i + 1) ((2 * n) + 4))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_27 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i < ((2 * n) + 4))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((2 * n) + 4))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))) ,
  (int64Array.full Q (i + 1) (lQ ++ ((0 : Int) :: (@List.nil Int))))
  ** (int64Array.undef_seg Q (i + 1) ((2 * n) + 4))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_28 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i < ((2 * n) + 4))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((2 * n) + 4))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q i lQ)
  ** (int64Array.undef_seg Q i ((2 * n) + 4))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_29 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i >= ((2 * n) + 4))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((2 * n) + 4))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q i lQ)
  ** (int64Array.undef_seg Q i ((2 * n) + 4))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_30 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i >= ((2 * n) + 4))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((2 * n) + 4))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q i lQ)
  ** (int64Array.undef_seg Q i ((2 * n) + 4))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  “ ((1 ≠ (-9223372036854775808)) ∨ (m ≠ (-1))) ” &&
  “ (m ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_31 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i >= ((2 * n) + 4))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((2 * n) + 4))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q i lQ)
  ** (int64Array.undef_seg Q i ((2 * n) + 4))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_32 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i >= ((2 * n) + 4))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((2 * n) + 4))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))) ,
  (((pow2 + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Z.rem 1 m)))
  ** (int64Array.undef_seg pow2 1 (n + 2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q i lQ)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_33 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (lQ = (Zeros (((2 * n) + 4))))) (PreH16 : (((@Zlength Int) (lpow2)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) ,
  (int64Array.full pow2 (i + 1) (lpow2 ++ ((Z.rem ((Znth (i - 1) lpow2 (0 : Int)) * 2) m) :: (@List.nil Int))))
  ** (int64Array.undef_seg pow2 (i + 1) (n + 2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_34 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (lQ = (Zeros (((2 * n) + 4))))) (PreH16 : (((@Zlength Int) (lpow2)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) ,
  (int64Array.full pow2 (i + 1) (lpow2 ++ ((Z.rem ((Znth (i - 1) lpow2 (0 : Int)) * 2) m) :: (@List.nil Int))))
  ** (int64Array.undef_seg pow2 (i + 1) (n + 2))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_35 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (lQ = (Zeros (((2 * n) + 4))))) (PreH16 : (((@Zlength Int) (lpow2)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) ,
  (int64Array.full pow2 i lpow2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 i (n + 2))
|--
  “ ((((Znth (i - 1) lpow2 (0 : Int)) * 2) ≠ (-9223372036854775808)) ∨ (m ≠ (-1))) ” &&
  “ (m ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_36 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (lQ = (Zeros (((2 * n) + 4))))) (PreH16 : (((@Zlength Int) (lpow2)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) ,
  (int64Array.full pow2 i lpow2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 i (n + 2))
|--
  “ (((Znth (i - 1) lpow2 (0 : Int)) * 2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - 1) lpow2 (0 : Int)) * 2)) ”
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (lQ = (Zeros (((2 * n) + 4))))) (PreH16 : (((@Zlength Int) (lpow2)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) ,
  (int64Array.full pow2 i lpow2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 i (n + 2))
|--
  “ (((Znth (i - 1) lpow2 (0 : Int)) * 2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - 1) lpow2 (0 : Int)) * 2)) ”
)

noncomputable def solver_safety_wit_36_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (lQ = (Zeros (((2 * n) + 4))))) (PreH16 : (((@Zlength Int) (lpow2)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) ,
  (int64Array.full pow2 i lpow2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 i (n + 2))
|--
  “ (((Znth (i - 1) lpow2 (0 : Int)) * 2) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_36_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (lQ = (Zeros (((2 * n) + 4))))) (PreH16 : (((@Zlength Int) (lpow2)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) ,
  (int64Array.full pow2 i lpow2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 i (n + 2))
|--
  “ ((-9223372036854775808) <= ((Znth (i - 1) lpow2 (0 : Int)) * 2)) ”

noncomputable def solver_safety_wit_37 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (lQ = (Zeros (((2 * n) + 4))))) (PreH16 : (((@Zlength Int) (lpow2)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 i lpow2)
  ** (int64Array.undef_seg pow2 i (n + 2))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_38 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (lQ = (Zeros (((2 * n) + 4))))) (PreH16 : (((@Zlength Int) (lpow2)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 i lpow2)
  ** (int64Array.undef_seg pow2 i (n + 2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_39 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (lQ = (Zeros (((2 * n) + 4))))) (PreH16 : (((@Zlength Int) (lpow2)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) ,
  (int64Array.full pow2 i lpow2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 i (n + 2))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_40 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (lQ = (Zeros (((2 * n) + 4))))) (PreH16 : (((@Zlength Int) (lpow2)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 i lpow2)
  ** (int64Array.undef_seg pow2 i (n + 2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_41 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH10 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH11 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH12 : (((@Zlength Int) (lP)) = (n + 2))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH14 : (lA = (DPA (m) (n) ((i - 1))))) (PreH15 : (lQ = (DPQ (m) (n) ((i - 1))))) ,
  ((( &( "blocked" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_42 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH10 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH11 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH12 : (((@Zlength Int) (lP)) = (n + 2))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH14 : (lA = (DPA (m) (n) ((i - 1))))) (PreH15 : (lQ = (DPQ (m) (n) ((i - 1))))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "blocked" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_43 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "d" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((i - j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - j)) ”

noncomputable def solver_safety_wit_44 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "w" ) )) # Int64 |->_)
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((1 ≠ (-9223372036854775808)) ∨ (m ≠ (-1))) ” &&
  “ (m ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_45 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "w" ) )) # Int64 |->_)
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_46 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "z0" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((((i - j) + j) + 2) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_47 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "z0" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((((i - j) + j) + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i - j) + j) + 2)) ”

noncomputable def solver_safety_wit_48 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "z0" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((i - j) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - j) + j)) ”

noncomputable def solver_safety_wit_49 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "z0" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_50 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "z0" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_51 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "Lmax" ) )) # Int |->_)
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2))) ”
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "Lmax" ) )) # Int |->_)
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2))) ”
)

noncomputable def solver_safety_wit_51_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "Lmax" ) )) # Int |->_)
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX) ”

noncomputable def solver_safety_wit_51_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "Lmax" ) )) # Int |->_)
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((INT_MIN) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2))) ”

noncomputable def solver_safety_wit_52 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_53 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j) >= INT_MIN)) (PreH18 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH19 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : ((0 : Int) <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Int) (lA)) = (n + 2))) (PreH32 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH33 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH34 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH35 : (((@Zlength Int) (lP)) = (n + 2))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH40 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) ≠ (-9223372036854775808)) ∨ (m ≠ (-1))) ” &&
  “ (m ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_54 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j) >= INT_MIN)) (PreH18 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH19 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : ((0 : Int) <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Int) (lA)) = (n + 2))) (PreH32 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH33 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH34 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH35 : (((@Zlength Int) (lP)) = (n + 2))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH40 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m)) ”
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j) >= INT_MIN)) (PreH18 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH19 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : ((0 : Int) <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Int) (lA)) = (n + 2))) (PreH32 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH33 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH34 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH35 : (((@Zlength Int) (lP)) = (n + 2))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH40 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m)) ”
)

noncomputable def solver_safety_wit_54_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j) >= INT_MIN)) (PreH18 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH19 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : ((0 : Int) <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Int) (lA)) = (n + 2))) (PreH32 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH33 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH34 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH35 : (((@Zlength Int) (lP)) = (n + 2))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH40 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_54_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j) >= INT_MIN)) (PreH18 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH19 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : ((0 : Int) <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Int) (lA)) = (n + 2))) (PreH32 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH33 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH34 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH35 : (((@Zlength Int) (lP)) = (n + 2))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH40 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((-9223372036854775808) <= ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m)) ”

noncomputable def solver_safety_wit_55 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j) >= INT_MIN)) (PreH18 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH19 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : ((0 : Int) <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Int) (lA)) = (n + 2))) (PreH32 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH33 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH34 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH35 : (((@Zlength Int) (lP)) = (n + 2))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH40 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m))) ”
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j) >= INT_MIN)) (PreH18 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH19 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : ((0 : Int) <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Int) (lA)) = (n + 2))) (PreH32 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH33 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH34 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH35 : (((@Zlength Int) (lP)) = (n + 2))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH40 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m))) ”
)

noncomputable def solver_safety_wit_55_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j) >= INT_MIN)) (PreH18 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH19 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : ((0 : Int) <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Int) (lA)) = (n + 2))) (PreH32 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH33 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH34 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH35 : (((@Zlength Int) (lP)) = (n + 2))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH40 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_55_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j) >= INT_MIN)) (PreH18 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH19 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : ((0 : Int) <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Int) (lA)) = (n + 2))) (PreH32 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH33 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH34 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH35 : (((@Zlength Int) (lP)) = (n + 2))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH40 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((-9223372036854775808) <= (((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m))) ”

noncomputable def solver_safety_wit_56 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j) >= INT_MIN)) (PreH18 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH19 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : ((0 : Int) <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Int) (lA)) = (n + 2))) (PreH32 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH33 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH34 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH35 : (((@Zlength Int) (lP)) = (n + 2))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH40 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((1 ≠ (-9223372036854775808)) ∨ (m ≠ (-1))) ” &&
  “ (m ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_57 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j) >= INT_MIN)) (PreH18 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH19 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : ((0 : Int) <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Int) (lA)) = (n + 2))) (PreH32 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH33 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH34 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH35 : (((@Zlength Int) (lP)) = (n + 2))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH40 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j) >= INT_MIN)) (PreH18 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH19 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : ((0 : Int) <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Int) (lA)) = (n + 2))) (PreH32 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH33 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH34 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH35 : (((@Zlength Int) (lP)) = (n + 2))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH40 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int)))) ”
)

noncomputable def solver_safety_wit_57_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j) >= INT_MIN)) (PreH18 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH19 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : ((0 : Int) <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Int) (lA)) = (n + 2))) (PreH32 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH33 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH34 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH35 : (((@Zlength Int) (lP)) = (n + 2))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH40 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_57_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j) >= INT_MIN)) (PreH18 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH19 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : ((0 : Int) <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Int) (lA)) = (n + 2))) (PreH32 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH33 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH34 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH35 : (((@Zlength Int) (lP)) = (n + 2))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH40 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((-9223372036854775808) <= ((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int)))) ”

noncomputable def solver_safety_wit_58 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j) >= INT_MIN)) (PreH18 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH19 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : ((0 : Int) <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Int) (lA)) = (n + 2))) (PreH32 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH33 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH34 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH35 : (((@Zlength Int) (lP)) = (n + 2))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH40 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_59 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j) >= INT_MIN)) (PreH18 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH19 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : ((0 : Int) <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Int) (lA)) = (n + 2))) (PreH32 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH33 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH34 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH35 : (((@Zlength Int) (lP)) = (n + 2))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH40 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "D" ) )) # Int |->_)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((((i - j) - j) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i - j) - j) - 1)) ”

noncomputable def solver_safety_wit_60 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j) >= INT_MIN)) (PreH18 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH19 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : ((0 : Int) <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Int) (lA)) = (n + 2))) (PreH32 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH33 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH34 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH35 : (((@Zlength Int) (lP)) = (n + 2))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH40 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "D" ) )) # Int |->_)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((i - j) - j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - j) - j)) ”

noncomputable def solver_safety_wit_61 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j) >= INT_MIN)) (PreH18 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH19 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : ((0 : Int) <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Int) (lA)) = (n + 2))) (PreH32 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH33 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH34 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH35 : (((@Zlength Int) (lP)) = (n + 2))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH40 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "D" ) )) # Int |->_)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_62 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH2 : (j < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= i)) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (((@Zlength Int) (lA)) = (n + 2))) (PreH14 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH15 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH16 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH17 : (((@Zlength Int) (lP)) = (n + 2))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH19 : (lA = (DPA (m) (n) ((i - 1))))) (PreH20 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH21 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH22 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "D" ) )) # Int |->_)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((((i - j) - j) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i - j) - j) - 1)) ”

noncomputable def solver_safety_wit_63 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH2 : (j < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= i)) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (((@Zlength Int) (lA)) = (n + 2))) (PreH14 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH15 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH16 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH17 : (((@Zlength Int) (lP)) = (n + 2))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH19 : (lA = (DPA (m) (n) ((i - 1))))) (PreH20 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH21 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH22 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "D" ) )) # Int |->_)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((i - j) - j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - j) - j)) ”

noncomputable def solver_safety_wit_64 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH2 : (j < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= i)) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (((@Zlength Int) (lA)) = (n + 2))) (PreH14 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH15 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH16 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH17 : (((@Zlength Int) (lP)) = (n + 2))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH19 : (lA = (DPA (m) (n) ((i - 1))))) (PreH20 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH21 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH22 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "D" ) )) # Int |->_)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_65 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j) >= INT_MIN)) (PreH18 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH19 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : ((0 : Int) <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Int) (lA)) = (n + 2))) (PreH32 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH33 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH34 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH35 : (((@Zlength Int) (lP)) = (n + 2))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH40 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_66 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH2 : (j < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= i)) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (((@Zlength Int) (lA)) = (n + 2))) (PreH14 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH15 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH16 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH17 : (((@Zlength Int) (lP)) = (n + 2))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH19 : (lA = (DPA (m) (n) ((i - 1))))) (PreH20 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH21 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH22 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_67 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) ≠ (-9223372036854775808)) ∨ (m ≠ (-1))) ” &&
  “ (m ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_68 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int)))) ”
)

noncomputable def solver_safety_wit_68_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_68_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((-9223372036854775808) <= ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int)))) ”

noncomputable def solver_safety_wit_69 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) ≠ (-9223372036854775808)) ∨ (m ≠ (-1))) ” &&
  “ (m ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_70 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int)))) ”
)

noncomputable def solver_safety_wit_70_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_70_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((-9223372036854775808) <= ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int)))) ”

noncomputable def solver_safety_wit_71 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) ≠ (-9223372036854775808)) ∨ (m ≠ (-1))) ” &&
  “ (m ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_72 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m))) ”
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m))) ”
)

noncomputable def solver_safety_wit_72_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_72_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((-9223372036854775808) <= ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m))) ”

noncomputable def solver_safety_wit_73 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) ≠ (-9223372036854775808)) ∨ (m ≠ (-1))) ” &&
  “ (m ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_74 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m))) ”
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m))) ”
)

noncomputable def solver_safety_wit_74_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_74_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((-9223372036854775808) <= ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m))) ”

noncomputable def solver_safety_wit_75 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) ≠ (-9223372036854775808)) ∨ (m ≠ (-1))) ” &&
  “ (m ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_76 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m))) ”
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m))) ”
)

noncomputable def solver_safety_wit_76_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_76_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((-9223372036854775808) <= ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m))) ”

noncomputable def solver_safety_wit_77 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((((Znth j lA (0 : Int)) * (Z.rem 1 m)) ≠ (-9223372036854775808)) ∨ (m ≠ (-1))) ” &&
  “ (m ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_78 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Znth j lA (0 : Int)) * (Z.rem 1 m)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth j lA (0 : Int)) * (Z.rem 1 m))) ”
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Znth j lA (0 : Int)) * (Z.rem 1 m)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth j lA (0 : Int)) * (Z.rem 1 m))) ”
)

noncomputable def solver_safety_wit_78_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Znth j lA (0 : Int)) * (Z.rem 1 m)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_78_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((-9223372036854775808) <= ((Znth j lA (0 : Int)) * (Z.rem 1 m))) ”

noncomputable def solver_safety_wit_79 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) ≠ (-9223372036854775808)) ∨ (m ≠ (-1))) ” &&
  “ (m ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_80 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_80_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_80_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((-9223372036854775808) <= (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int)))) ”

noncomputable def solver_safety_wit_81 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) ≠ (-9223372036854775808)) ∨ (m ≠ (-1))) ” &&
  “ (m ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_82 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_82_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_82_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((-9223372036854775808) <= (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int)))) ”

noncomputable def solver_safety_wit_83 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)) (0 : Int))) ≠ (-9223372036854775808)) ∨ (m ≠ (-1))) ” &&
  “ (m ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_84 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)) (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_84_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_84_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((-9223372036854775808) <= (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)) (0 : Int)))) ”

noncomputable def solver_safety_wit_85 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)) (0 : Int))) ≠ (-9223372036854775808)) ∨ (m ≠ (-1))) ” &&
  “ (m ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_86 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)) (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_86_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_86_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((-9223372036854775808) <= (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)) (0 : Int)))) ”

noncomputable def solver_safety_wit_87 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m)))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_88 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m)))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_89 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m)))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_90 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m)))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_91 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)) (0 : Int))) m)))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_92 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)) (0 : Int))) m)))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_93 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)) (0 : Int))) m)))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_94 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)) (0 : Int))) m)))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_95 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((((Z.rem ((Znth (i - 1) lpow2 (0 : Int)) - blocked) m) + m) ≠ (-9223372036854775808)) ∨ (m ≠ (-1))) ” &&
  “ (m ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_96 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Z.rem ((Znth (i - 1) lpow2 (0 : Int)) - blocked) m) + m) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Znth (i - 1) lpow2 (0 : Int)) - blocked) m) + m)) ”
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Z.rem ((Znth (i - 1) lpow2 (0 : Int)) - blocked) m) + m) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Znth (i - 1) lpow2 (0 : Int)) - blocked) m) + m)) ”
)

noncomputable def solver_safety_wit_96_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Z.rem ((Znth (i - 1) lpow2 (0 : Int)) - blocked) m) + m) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_96_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((-9223372036854775808) <= ((Z.rem ((Znth (i - 1) lpow2 (0 : Int)) - blocked) m) + m)) ”

noncomputable def solver_safety_wit_97 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((((Znth (i - 1) lpow2 (0 : Int)) - blocked) ≠ (-9223372036854775808)) ∨ (m ≠ (-1))) ” &&
  “ (m ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_98 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Znth (i - 1) lpow2 (0 : Int)) - blocked) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - 1) lpow2 (0 : Int)) - blocked)) ”
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Znth (i - 1) lpow2 (0 : Int)) - blocked) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - 1) lpow2 (0 : Int)) - blocked)) ”
)

noncomputable def solver_safety_wit_98_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((Znth (i - 1) lpow2 (0 : Int)) - blocked) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_98_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((-9223372036854775808) <= ((Znth (i - 1) lpow2 (0 : Int)) - blocked)) ”

noncomputable def solver_safety_wit_99 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_100 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_101 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= blocked)) (PreH8 : (blocked < m)) (PreH9 : (((@Zlength Int) (lA)) = (n + 2))) (PreH10 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH11 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH12 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH13 : (((@Zlength Int) (lP)) = (n + 2))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH15 : (lA = (DPA (m) (n) (i)))) (PreH16 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH17 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH18 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "run" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_102 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= blocked)) (PreH8 : (blocked < m)) (PreH9 : (((@Zlength Int) (lA)) = (n + 2))) (PreH10 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH11 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH12 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH13 : (((@Zlength Int) (lP)) = (n + 2))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH15 : (lA = (DPA (m) (n) (i)))) (PreH16 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH17 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH18 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "q" ) )) # Int |->_)
  ** ((( &( "run" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_103 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q <= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= q)) (PreH9 : (q <= (i + 1))) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : ((0 : Int) <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH23 : (run = (RowRun (m) (n) (i) (q)))) (PreH24 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  ((( &( "c" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_104 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q = (0 : Int))) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= q)) (PreH10 : (q <= (i + 1))) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  ((( &( "c" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_105 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q = (0 : Int))) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= q)) (PreH10 : (q <= (i + 1))) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  ((( &( "c" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((run + (0 : Int)) ≠ (-9223372036854775808)) ∨ (m ≠ (-1))) ” &&
  “ (m ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_106 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q = (0 : Int))) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= q)) (PreH10 : (q <= (i + 1))) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  ((( &( "c" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((run + (0 : Int)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (run + (0 : Int))) ”

noncomputable def solver_safety_wit_107 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q < i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "c" ) )) # Int64 |-> ((Znth q lBrow (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((run + (Znth q lBrow (0 : Int))) ≠ (-9223372036854775808)) ∨ (m ≠ (-1))) ” &&
  “ (m ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_108 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q < i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "c" ) )) # Int64 |-> ((Znth q lBrow (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((run + (Znth q lBrow (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (run + (Znth q lBrow (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q < i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "c" ) )) # Int64 |-> ((Znth q lBrow (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((run + (Znth q lBrow (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (run + (Znth q lBrow (0 : Int)))) ”
)

noncomputable def solver_safety_wit_108_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q < i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "c" ) )) # Int64 |-> ((Znth q lBrow (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((run + (Znth q lBrow (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_108_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q < i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "c" ) )) # Int64 |-> ((Znth q lBrow (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((-9223372036854775808) <= (run + (Znth q lBrow (0 : Int)))) ”

noncomputable def solver_safety_wit_109 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q >= i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full A (n + 2) lA)
  ** ((( &( "c" ) )) # Int64 |-> ((Znth i lA (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (((run + (Znth i lA (0 : Int))) ≠ (-9223372036854775808)) ∨ (m ≠ (-1))) ” &&
  “ (m ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_110 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q >= i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full A (n + 2) lA)
  ** ((( &( "c" ) )) # Int64 |-> ((Znth i lA (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((run + (Znth i lA (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (run + (Znth i lA (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q >= i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full A (n + 2) lA)
  ** ((( &( "c" ) )) # Int64 |-> ((Znth i lA (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((run + (Znth i lA (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (run + (Znth i lA (0 : Int)))) ”
)

noncomputable def solver_safety_wit_110_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q >= i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full A (n + 2) lA)
  ** ((( &( "c" ) )) # Int64 |-> ((Znth i lA (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((run + (Znth i lA (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_110_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q >= i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full A (n + 2) lA)
  ** ((( &( "c" ) )) # Int64 |-> ((Znth i lA (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((-9223372036854775808) <= (run + (Znth i lA (0 : Int)))) ”

noncomputable def solver_safety_wit_111 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q = (0 : Int))) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= q)) (PreH10 : (q <= (i + 1))) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full P (n + 2) ((@replace_Znth Int) (q) ((Z.rem (run + (0 : Int)) m)) (lP)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> ((Z.rem (run + (0 : Int)) m)))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
|--
  “ ((q + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (q + 1)) ”

noncomputable def solver_safety_wit_112 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q = (0 : Int))) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= q)) (PreH10 : (q <= (i + 1))) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full P (n + 2) ((@replace_Znth Int) (q) ((Z.rem (run + (0 : Int)) m)) (lP)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> ((Z.rem (run + (0 : Int)) m)))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_113 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q < i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full P (n + 2) ((@replace_Znth Int) (q) ((Z.rem (run + (Znth q lBrow (0 : Int))) m)) (lP)))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> ((Z.rem (run + (Znth q lBrow (0 : Int))) m)))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
|--
  “ ((q + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (q + 1)) ”

noncomputable def solver_safety_wit_114 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q < i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full P (n + 2) ((@replace_Znth Int) (q) ((Z.rem (run + (Znth q lBrow (0 : Int))) m)) (lP)))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> ((Z.rem (run + (Znth q lBrow (0 : Int))) m)))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_115 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q >= i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full P (n + 2) ((@replace_Znth Int) (q) ((Z.rem (run + (Znth i lA (0 : Int))) m)) (lP)))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> ((Z.rem (run + (Znth i lA (0 : Int))) m)))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
|--
  “ ((q + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (q + 1)) ”

noncomputable def solver_safety_wit_116 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q >= i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full P (n + 2) ((@replace_Znth Int) (q) ((Z.rem (run + (Znth i lA (0 : Int))) m)) (lP)))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> ((Z.rem (run + (Znth i lA (0 : Int))) m)))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_117 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= q)) (PreH9 : (q <= (i + 1))) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : ((0 : Int) <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH23 : (run = (RowRun (m) (n) (i) (q)))) (PreH24 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  ((( &( "t" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_118 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (t < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= t)) (PreH9 : (t <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : ((0 : Int) <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH23 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH24 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((2 * n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * n)) ”

noncomputable def solver_safety_wit_119 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (t < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= t)) (PreH9 : (t <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : ((0 : Int) <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH23 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH24 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((i + t) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + t)) ”

noncomputable def solver_safety_wit_120 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (t < i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= t)) (PreH9 : (t <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : ((0 : Int) <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH23 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH24 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_121 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((i + t) > (2 * n))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= t)) (PreH10 : (t <= i)) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ False ”

noncomputable def solver_safety_wit_122 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((i + t) <= (2 * n))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= t)) (PreH10 : (t <= i)) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((i + t) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + t)) ”

noncomputable def solver_safety_wit_123 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((i + t) <= (2 * n))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= t)) (PreH10 : (t <= i)) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full P (n + 2) lP)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
|--
  “ ((((Znth (i + t) lQ (0 : Int)) + (Znth t lP (0 : Int))) ≠ (-9223372036854775808)) ∨ (m ≠ (-1))) ” &&
  “ (m ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_124 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((i + t) <= (2 * n))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= t)) (PreH10 : (t <= i)) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full P (n + 2) lP)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
|--
  “ (((Znth (i + t) lQ (0 : Int)) + (Znth t lP (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i + t) lQ (0 : Int)) + (Znth t lP (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((i + t) <= (2 * n))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= t)) (PreH10 : (t <= i)) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full P (n + 2) lP)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
|--
  “ (((Znth (i + t) lQ (0 : Int)) + (Znth t lP (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i + t) lQ (0 : Int)) + (Znth t lP (0 : Int)))) ”
)

noncomputable def solver_safety_wit_124_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((i + t) <= (2 * n))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= t)) (PreH10 : (t <= i)) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full P (n + 2) lP)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
|--
  “ (((Znth (i + t) lQ (0 : Int)) + (Znth t lP (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_124_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((i + t) <= (2 * n))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= t)) (PreH10 : (t <= i)) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full P (n + 2) lP)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
|--
  “ ((-9223372036854775808) <= ((Znth (i + t) lQ (0 : Int)) + (Znth t lP (0 : Int)))) ”

noncomputable def solver_safety_wit_125 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((i + t) <= (2 * n))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= t)) (PreH10 : (t <= i)) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((i + t) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + t)) ”

noncomputable def solver_safety_wit_126 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((i + t) <= (2 * n))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= t)) (PreH10 : (t <= i)) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full Q ((2 * n) + 4) ((@replace_Znth Int) ((i + t)) ((Z.rem ((Znth (i + t) lQ (0 : Int)) + (Znth t lP (0 : Int))) m)) (lQ)))
  ** (int64Array.full P (n + 2) lP)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
|--
  “ ((t + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (t + 1)) ”

noncomputable def solver_safety_wit_127 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((i + t) <= (2 * n))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= t)) (PreH10 : (t <= i)) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full Q ((2 * n) + 4) ((@replace_Znth Int) ((i + t)) ((Z.rem ((Znth (i + t) lQ (0 : Int)) + (Znth t lP (0 : Int))) m)) (lQ)))
  ** (int64Array.full P (n + 2) lP)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_128 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= blocked)) (PreH8 : (blocked < m)) (PreH9 : ((0 : Int) <= run)) (PreH10 : (run < m)) (PreH11 : (((@Zlength Int) (lA)) = (n + 2))) (PreH12 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH13 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH14 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH15 : (((@Zlength Int) (lP)) = (n + 2))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH17 : (lA = (DPA (m) (n) (i)))) (PreH18 : (lQ = (DPQ (m) (n) (i)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_129 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= blocked)) (PreH8 : (blocked < m)) (PreH9 : ((0 : Int) <= run)) (PreH10 : (run < m)) (PreH11 : (((@Zlength Int) (lA)) = (n + 2))) (PreH12 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH13 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH14 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH15 : (((@Zlength Int) (lP)) = (n + 2))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH17 : (lA = (DPA (m) (n) (i)))) (PreH18 : (lQ = (DPQ (m) (n) (i)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (n : Int) (m : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) (retval_5 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  (int64Array.undef_full retval_5 (n + 2))
  ** (int64Array.undef_full retval_4 (n + 2))
  ** (int64Array.undef_full retval_3 (n + 2))
  ** (int64Array.undef_full retval_2 ((2 * n) + 4))
  ** (int64Array.undef_full retval (n + 2))
|--
  EX lA : (List Int), EX lBrow : (List Int), EX lP : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n + 2)) ” &&
  “ (((@Zlength Int) (lA)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (lBrow)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (lP)) = (0 : Int)) ” &&
  “ (lA = (Zeros ((0 : Int)))) ” &&
  “ (lBrow = (Zeros ((0 : Int)))) ” &&
  “ (lP = (Zeros ((0 : Int)))) ”
  &&  (int64Array.full retval (0 : Int) lA)
  ** (int64Array.undef_seg retval (0 : Int) (n + 2))
  ** (int64Array.full retval_4 (0 : Int) lBrow)
  ** (int64Array.undef_seg retval_4 (0 : Int) (n + 2))
  ** (int64Array.full retval_5 (0 : Int) lP)
  ** (int64Array.undef_seg retval_5 (0 : Int) (n + 2))
  ** (int64Array.undef_full retval_2 ((2 * n) + 4))
  ** (int64Array.undef_full retval_3 (n + 2))
) ∨
(
forall (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  TT && emp 
|--
  “ (((@Zlength Int) ((Zeros ((0 : Int))))) = (0 : Int)) ” &&
  “ (((@Zlength Int) ((Zeros ((0 : Int))))) = (0 : Int)) ” &&
  “ (((@Zlength Int) ((Zeros ((0 : Int))))) = (0 : Int)) ” &&
  “ ((Zeros ((0 : Int))) = (@List.nil Int)) ” &&
  “ ((Zeros ((0 : Int))) = (@List.nil Int)) ” &&
  “ ((Zeros ((0 : Int))) = (@List.nil Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  (((@Zlength Int) ((Zeros ((0 : Int))))) = (0 : Int))

noncomputable def solver_entail_wit_1_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  (((@Zlength Int) ((Zeros ((0 : Int))))) = (0 : Int))

noncomputable def solver_entail_wit_1_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  (((@Zlength Int) ((Zeros ((0 : Int))))) = (0 : Int))

noncomputable def solver_entail_wit_1_split_goal_4 : Prop :=
  forall (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  ((Zeros ((0 : Int))) = (@List.nil Int))

noncomputable def solver_entail_wit_1_split_goal_5 : Prop :=
  forall (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  ((Zeros ((0 : Int))) = (@List.nil Int))

noncomputable def solver_entail_wit_1_split_goal_6 : Prop :=
  forall (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  ((Zeros ((0 : Int))) = (@List.nil Int))

noncomputable def solver_entail_wit_2 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i < (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  (int64Array.full P (i + 1) (lP ++ ((0 : Int) :: (@List.nil Int))))
  ** (int64Array.undef_seg P (i + 1) (n + 2))
  ** (int64Array.full Brow (i + 1) (lBrow ++ ((0 : Int) :: (@List.nil Int))))
  ** (int64Array.undef_seg Brow (i + 1) (n + 2))
  ** (int64Array.full A (i + 1) (lA ++ ((0 : Int) :: (@List.nil Int))))
  ** (int64Array.undef_seg A (i + 1) (n + 2))
  ** (int64Array.undef_full Q ((2 * n) + 4))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  EX lA_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 2)) ” &&
  “ (((@Zlength Int) (lA_2)) = (i + 1)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (i + 1)) ” &&
  “ (((@Zlength Int) (lP_2)) = (i + 1)) ” &&
  “ (lA_2 = (Zeros ((i + 1)))) ” &&
  “ (lBrow_2 = (Zeros ((i + 1)))) ” &&
  “ (lP_2 = (Zeros ((i + 1)))) ”
  &&  (int64Array.full A (i + 1) lA_2)
  ** (int64Array.undef_seg A (i + 1) (n + 2))
  ** (int64Array.full Brow (i + 1) lBrow_2)
  ** (int64Array.undef_seg Brow (i + 1) (n + 2))
  ** (int64Array.full P (i + 1) lP_2)
  ** (int64Array.undef_seg P (i + 1) (n + 2))
  ** (int64Array.undef_full Q ((2 * n) + 4))
  ** (int64Array.undef_full pow2 (n + 2))
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) ,
forall (PreH1 : (i < (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  TT && emp 
|--
  “ (((@Zlength Int) ((Zeros ((i + 1))))) = (i + 1)) ” &&
  “ (((@Zlength Int) ((Zeros ((i + 1))))) = (i + 1)) ” &&
  “ (((@Zlength Int) ((Zeros ((i + 1))))) = (i + 1)) ” &&
  “ ((lP ++ ((0 : Int) :: (@List.nil Int))) = (Zeros ((i + 1)))) ” &&
  “ ((lBrow ++ ((0 : Int) :: (@List.nil Int))) = (Zeros ((i + 1)))) ” &&
  “ ((lA ++ ((0 : Int) :: (@List.nil Int))) = (Zeros ((i + 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) ,
forall (PreH1 : (i < (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  (((@Zlength Int) ((Zeros ((i + 1))))) = (i + 1))

noncomputable def solver_entail_wit_2_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) ,
forall (PreH1 : (i < (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  (((@Zlength Int) ((Zeros ((i + 1))))) = (i + 1))

noncomputable def solver_entail_wit_2_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) ,
forall (PreH1 : (i < (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  (((@Zlength Int) ((Zeros ((i + 1))))) = (i + 1))

noncomputable def solver_entail_wit_2_split_goal_4 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) ,
forall (PreH1 : (i < (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  ((lP ++ ((0 : Int) :: (@List.nil Int))) = (Zeros ((i + 1))))

noncomputable def solver_entail_wit_2_split_goal_5 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) ,
forall (PreH1 : (i < (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  ((lBrow ++ ((0 : Int) :: (@List.nil Int))) = (Zeros ((i + 1))))

noncomputable def solver_entail_wit_2_split_goal_6 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) ,
forall (PreH1 : (i < (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  ((lA ++ ((0 : Int) :: (@List.nil Int))) = (Zeros ((i + 1))))

noncomputable def solver_entail_wit_3 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i >= (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  (int64Array.full A i lA)
  ** (int64Array.undef_seg A i (n + 2))
  ** (int64Array.full Brow i lBrow)
  ** (int64Array.undef_seg Brow i (n + 2))
  ** (int64Array.full P i lP)
  ** (int64Array.undef_seg P i (n + 2))
  ** (int64Array.undef_full Q ((2 * n) + 4))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  EX lA_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int), EX lQ : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ (lA_2 = (Zeros ((n + 2)))) ” &&
  “ (lBrow_2 = (Zeros ((n + 2)))) ” &&
  “ (lP_2 = (Zeros ((n + 2)))) ” &&
  “ (((@Zlength Int) (lQ)) = (0 : Int)) ” &&
  “ (lQ = (Zeros ((0 : Int)))) ”
  &&  (int64Array.full A (n + 2) lA_2)
  ** (int64Array.full Brow (n + 2) lBrow_2)
  ** (int64Array.full P (n + 2) lP_2)
  ** (int64Array.full Q (0 : Int) lQ)
  ** (int64Array.undef_seg Q (0 : Int) ((2 * n) + 4))
  ** (int64Array.undef_full pow2 (n + 2))
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (i >= (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  (int64Array.full A i lA)
  ** (int64Array.full Brow i lBrow)
  ** (int64Array.full P i lP)
|--
  “ (((@Zlength Int) ((Zeros ((0 : Int))))) = (0 : Int)) ” &&
  “ (((@Zlength Int) ((Zeros ((n + 2))))) = (n + 2)) ” &&
  “ (((@Zlength Int) ((Zeros ((n + 2))))) = (n + 2)) ” &&
  “ (((@Zlength Int) ((Zeros ((n + 2))))) = (n + 2)) ” &&
  “ ((Zeros ((0 : Int))) = (@List.nil Int)) ”
  &&  (int64Array.full A (n + 2) (Zeros ((n + 2))))
  ** (int64Array.full Brow (n + 2) (Zeros ((n + 2))))
  ** (int64Array.full P (n + 2) (Zeros ((n + 2))))
)

noncomputable def solver_entail_wit_3_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (i >= (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  (int64Array.full A i lA)
  ** (int64Array.full Brow i lBrow)
  ** (int64Array.full P i lP)
|--
  “ (((@Zlength Int) ((Zeros ((0 : Int))))) = (0 : Int)) ”

noncomputable def solver_entail_wit_3_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (i >= (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  (int64Array.full A i lA)
  ** (int64Array.full Brow i lBrow)
  ** (int64Array.full P i lP)
|--
  “ (((@Zlength Int) ((Zeros ((n + 2))))) = (n + 2)) ”

noncomputable def solver_entail_wit_3_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (i >= (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  (int64Array.full A i lA)
  ** (int64Array.full Brow i lBrow)
  ** (int64Array.full P i lP)
|--
  “ (((@Zlength Int) ((Zeros ((n + 2))))) = (n + 2)) ”

noncomputable def solver_entail_wit_3_split_goal_4 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (i >= (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  (int64Array.full A i lA)
  ** (int64Array.full Brow i lBrow)
  ** (int64Array.full P i lP)
|--
  “ (((@Zlength Int) ((Zeros ((n + 2))))) = (n + 2)) ”

noncomputable def solver_entail_wit_3_split_goal_5 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (i >= (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  (int64Array.full A i lA)
  ** (int64Array.full Brow i lBrow)
  ** (int64Array.full P i lP)
|--
  “ ((Zeros ((0 : Int))) = (@List.nil Int)) ”

noncomputable def solver_entail_wit_3_split_goal_spatial : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (i >= (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  (int64Array.full A i lA)
  ** (int64Array.full Brow i lBrow)
  ** (int64Array.full P i lP)
|--
  (int64Array.full A (n + 2) (Zeros ((n + 2))))
  ** (int64Array.full Brow (n + 2) (Zeros ((n + 2))))
  ** (int64Array.full P (n + 2) (Zeros ((n + 2))))

noncomputable def solver_entail_wit_4 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i < ((2 * n) + 4))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((2 * n) + 4))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))) ,
  (int64Array.full Q (i + 1) (lQ ++ ((0 : Int) :: (@List.nil Int))))
  ** (int64Array.undef_seg Q (i + 1) ((2 * n) + 4))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
  ** (int64Array.undef_full pow2 (n + 2))
|--
  EX lA_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int), EX lQ_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ (lA_2 = (Zeros ((n + 2)))) ” &&
  “ (lBrow_2 = (Zeros ((n + 2)))) ” &&
  “ (lP_2 = (Zeros ((n + 2)))) ” &&
  “ (((@Zlength Int) (lQ_2)) = (i + 1)) ” &&
  “ (lQ_2 = (Zeros ((i + 1)))) ”
  &&  (int64Array.full A (n + 2) lA_2)
  ** (int64Array.full Brow (n + 2) lBrow_2)
  ** (int64Array.full P (n + 2) lP_2)
  ** (int64Array.full Q (i + 1) lQ_2)
  ** (int64Array.undef_seg Q (i + 1) ((2 * n) + 4))
  ** (int64Array.undef_full pow2 (n + 2))
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (i : Int) ,
forall (PreH1 : (i < ((2 * n) + 4))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((2 * n) + 4))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))) ,
  TT && emp 
|--
  “ (((@Zlength Int) ((Zeros ((i + 1))))) = (i + 1)) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ ((lQ ++ ((0 : Int) :: (@List.nil Int))) = (Zeros ((i + 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (i : Int) ,
forall (PreH1 : (i < ((2 * n) + 4))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((2 * n) + 4))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))) ,
  (((@Zlength Int) ((Zeros ((i + 1))))) = (i + 1))

noncomputable def solver_entail_wit_4_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (i : Int) ,
forall (PreH1 : (i < ((2 * n) + 4))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((2 * n) + 4))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))) ,
  (((@Zlength Int) (lA)) = (n + 2))

noncomputable def solver_entail_wit_4_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (i : Int) ,
forall (PreH1 : (i < ((2 * n) + 4))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((2 * n) + 4))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))) ,
  (((@Zlength Int) (lA)) = (n + 2))

noncomputable def solver_entail_wit_4_split_goal_4 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (i : Int) ,
forall (PreH1 : (i < ((2 * n) + 4))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((2 * n) + 4))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))) ,
  (((@Zlength Int) (lA)) = (n + 2))

noncomputable def solver_entail_wit_4_split_goal_5 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (i : Int) ,
forall (PreH1 : (i < ((2 * n) + 4))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((2 * n) + 4))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))) ,
  ((lQ ++ ((0 : Int) :: (@List.nil Int))) = (Zeros ((i + 1))))

noncomputable def solver_entail_wit_5 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i >= ((2 * n) + 4))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((2 * n) + 4))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))) ,
  (((pow2 + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Z.rem 1 m)))
  ** (int64Array.undef_seg pow2 1 (n + 2))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
  ** (int64Array.full Q i lQ)
|--
  EX lA_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int), EX lQ_2 : (List Int), EX lpow2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ (lA_2 = (Zeros ((n + 2)))) ” &&
  “ (lBrow_2 = (Zeros ((n + 2)))) ” &&
  “ (lP_2 = (Zeros ((n + 2)))) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (lQ_2 = (Zeros (((2 * n) + 4)))) ” &&
  “ (((@Zlength Int) (lpow2)) = 1) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ”
  &&  (int64Array.full A (n + 2) lA_2)
  ** (int64Array.full Brow (n + 2) lBrow_2)
  ** (int64Array.full P (n + 2) lP_2)
  ** (int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (int64Array.full pow2 1 lpow2)
  ** (int64Array.undef_seg pow2 1 (n + 2))
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (i : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH2 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH3 : (i >= ((2 * n) + 4))) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= ((2 * n) + 4))) (PreH10 : (((@Zlength Int) (lA)) = (n + 2))) (PreH11 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH12 : (((@Zlength Int) (lP)) = (n + 2))) (PreH13 : (lA = (Zeros ((n + 2))))) (PreH14 : (lBrow = (Zeros ((n + 2))))) (PreH15 : (lP = (Zeros ((n + 2))))) (PreH16 : (((@Zlength Int) (lQ)) = i)) (PreH17 : (lQ = (Zeros (i)))) ,
  (((pow2 + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Z.rem 1 m)))
  ** (int64Array.full Q i lQ)
|--
  EX lpow2 : (List Int),
  “ (lP = (Zeros ((n + 2)))) ” &&
  “ (lBrow = (Zeros ((n + 2)))) ” &&
  “ (lA = (Zeros ((n + 2)))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (((@Zlength Int) ((Zeros ((n + 2))))) = (n + 2)) ” &&
  “ (((@Zlength Int) ((Zeros ((n + 2))))) = (n + 2)) ” &&
  “ (((@Zlength Int) ((Zeros ((n + 2))))) = (n + 2)) ” &&
  “ (((@Zlength Int) ((Zeros (((2 * n) + 4))))) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lpow2)) = 1) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ”
  &&  (int64Array.full Q ((2 * n) + 4) (Zeros (((2 * n) + 4))))
  ** (int64Array.full pow2 1 lpow2)
)

noncomputable def solver_entail_wit_6 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (lQ = (Zeros (((2 * n) + 4))))) (PreH16 : (((@Zlength Int) (lpow2)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) ,
  (int64Array.full pow2 (i + 1) (lpow2 ++ ((Z.rem ((Znth (i - 1) lpow2 (0 : Int)) * 2) m) :: (@List.nil Int))))
  ** (int64Array.undef_seg pow2 (i + 1) (n + 2))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
|--
  EX lA_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int), EX lQ_2 : (List Int), EX lpow2_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ (lA_2 = (Zeros ((n + 2)))) ” &&
  “ (lBrow_2 = (Zeros ((n + 2)))) ” &&
  “ (lP_2 = (Zeros ((n + 2)))) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (lQ_2 = (Zeros (((2 * n) + 4)))) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ”
  &&  (int64Array.full A (n + 2) lA_2)
  ** (int64Array.full Brow (n + 2) lBrow_2)
  ** (int64Array.full P (n + 2) lP_2)
  ** (int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (int64Array.full pow2 (i + 1) lpow2_2)
  ** (int64Array.undef_seg pow2 (i + 1) (n + 2))
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (lQ = (Zeros (((2 * n) + 4))))) (PreH16 : (((@Zlength Int) (lpow2)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((@Znth Int) (k) ((lpow2 ++ ((Z.rem ((Znth (i - 1) lpow2 (0 : Int)) * 2) m) :: (@List.nil Int)))) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (((@Zlength Int) ((lpow2 ++ ((Z.rem ((Znth (i - 1) lpow2 (0 : Int)) * 2) m) :: (@List.nil Int))))) = (i + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (lQ = (Zeros (((2 * n) + 4))))) (PreH16 : (((@Zlength Int) (lpow2)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((@Znth Int) (k) ((lpow2 ++ ((Z.rem ((Znth (i - 1) lpow2 (0 : Int)) * 2) m) :: (@List.nil Int)))) ((0 : Int))) = (Pow2Mod (k) (m))))

noncomputable def solver_entail_wit_6_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (lQ = (Zeros (((2 * n) + 4))))) (PreH16 : (((@Zlength Int) (lpow2)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) ,
  (((@Zlength Int) ((lpow2 ++ ((Z.rem ((Znth (i - 1) lpow2 (0 : Int)) * 2) m) :: (@List.nil Int))))) = (i + 1))

noncomputable def solver_entail_wit_6_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (lQ = (Zeros (((2 * n) + 4))))) (PreH16 : (((@Zlength Int) (lpow2)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) ,
  (((@Zlength Int) (lQ)) = ((2 * n) + 4))

noncomputable def solver_entail_wit_6_split_goal_4 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (lQ = (Zeros (((2 * n) + 4))))) (PreH16 : (((@Zlength Int) (lpow2)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) ,
  (((@Zlength Int) (lA)) = (n + 2))

noncomputable def solver_entail_wit_6_split_goal_5 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (lQ = (Zeros (((2 * n) + 4))))) (PreH16 : (((@Zlength Int) (lpow2)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) ,
  (((@Zlength Int) (lA)) = (n + 2))

noncomputable def solver_entail_wit_6_split_goal_6 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (lQ = (Zeros (((2 * n) + 4))))) (PreH16 : (((@Zlength Int) (lpow2)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) ,
  (((@Zlength Int) (lA)) = (n + 2))

noncomputable def solver_entail_wit_7 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (lQ = (Zeros (((2 * n) + 4))))) (PreH16 : (((@Zlength Int) (lpow2)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full pow2 i lpow2)
  ** (int64Array.undef_seg pow2 i (n + 2))
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) ((1 - 1)))) ” &&
  “ (lQ_2 = (DPQ (m) (n) ((1 - 1)))) ”
  &&  (int64Array.full A (n + 2) lA_2)
  ** (int64Array.full pow2 (n + 1) lpow2_2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (int64Array.full Brow (n + 2) lBrow_2)
  ** (int64Array.full P (n + 2) lP_2)
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (i : Int) (pow2 : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (lQ = (Zeros (((2 * n) + 4))))) (PreH16 : (((@Zlength Int) (lpow2)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) ,
  (int64Array.full pow2 i lpow2)
|--
  EX lpow2_2 : (List Int),
  “ (lQ = (DPQ (m) (n) ((1 - 1)))) ” &&
  “ (lA = (DPA (m) (n) ((1 - 1)))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (((@Zlength Int) ((DPA (m) (n) ((1 - 1))))) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) ((DPQ (m) (n) ((1 - 1))))) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ”
  &&  (int64Array.full pow2 (n + 1) lpow2_2)
)

noncomputable def solver_entail_wit_8 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH10 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH11 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH12 : (((@Zlength Int) (lP)) = (n + 2))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH14 : (lA = (DPA (m) (n) ((i - 1))))) (PreH15 : (lQ = (DPQ (m) (n) ((i - 1))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= i) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ_2 = (DPQ (m) (n) ((i - 1)))) ” &&
  “ ((0 : Int) = (RowBlocked (m) (n) (i) ((1 - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < 1)) -> (((@Znth Int) (jj) (lBrow_2) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (int64Array.full A (n + 2) lA_2)
  ** (int64Array.full pow2 (n + 1) lpow2_2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (int64Array.full Brow (n + 2) lBrow_2)
  ** (int64Array.full P (n + 2) lP_2)
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH10 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH11 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH12 : (((@Zlength Int) (lP)) = (n + 2))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH14 : (lA = (DPA (m) (n) ((i - 1))))) (PreH15 : (lQ = (DPQ (m) (n) ((i - 1))))) ,
  TT && emp 
|--
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < 1)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ” &&
  “ ((0 : Int) = (RowBlocked (m) (n) (i) ((1 - 1)))) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH10 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH11 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH12 : (((@Zlength Int) (lP)) = (n + 2))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH14 : (lA = (DPA (m) (n) ((i - 1))))) (PreH15 : (lQ = (DPQ (m) (n) ((i - 1))))) ,
  forall (jj : Int), (((1 <= jj) ∧ (jj < 1)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))

noncomputable def solver_entail_wit_8_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH10 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH11 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH12 : (((@Zlength Int) (lP)) = (n + 2))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH14 : (lA = (DPA (m) (n) ((i - 1))))) (PreH15 : (lQ = (DPQ (m) (n) ((i - 1))))) ,
  ((0 : Int) = (RowBlocked (m) (n) (i) ((1 - 1))))

noncomputable def solver_entail_wit_8_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH10 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH11 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH12 : (((@Zlength Int) (lP)) = (n + 2))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH14 : (lA = (DPA (m) (n) ((i - 1))))) (PreH15 : (lQ = (DPQ (m) (n) ((i - 1))))) ,
  (((@Zlength Int) (lQ)) = ((2 * n) + 4))

noncomputable def solver_entail_wit_8_split_goal_4 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH10 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH11 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH12 : (((@Zlength Int) (lP)) = (n + 2))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH14 : (lA = (DPA (m) (n) ((i - 1))))) (PreH15 : (lQ = (DPQ (m) (n) ((i - 1))))) ,
  (((@Zlength Int) (lA)) = (n + 2))

noncomputable def solver_entail_wit_9 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH2 : (j < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= i)) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : (((@Zlength Int) (lA)) = (n + 2))) (PreH14 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH15 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH16 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH17 : (((@Zlength Int) (lP)) = (n + 2))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH19 : (lA = (DPA (m) (n) ((i - 1))))) (PreH20 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH21 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH22 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2))) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1)) ” &&
  “ (blocked <= 9223372036854775807) ” &&
  “ (m <= 9223372036854775807) ” &&
  “ ((Z.rem 1 m) <= 9223372036854775807) ” &&
  “ (blocked >= (-9223372036854775808)) ” &&
  “ (m >= (-9223372036854775808)) ” &&
  “ ((Z.rem 1 m) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((i - j) <= INT_MAX) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((i - j) >= INT_MIN) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1) ” &&
  “ (j < i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : (blocked <= 9223372036854775807)) (PreH2 : (m <= 9223372036854775807)) (PreH3 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH4 : (blocked >= (-9223372036854775808))) (PreH5 : (m >= (-9223372036854775808))) (PreH6 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH7 : (j <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((i - j) <= INT_MAX)) (PreH11 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH12 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : ((i - j) >= INT_MIN)) (PreH17 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH18 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH19 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : ((0 : Int) <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Int) (lA)) = (n + 2))) (PreH32 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH33 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH34 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH35 : (((@Zlength Int) (lP)) = (n + 2))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH40 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  TT && emp 
|--
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : (blocked <= 9223372036854775807)) (PreH2 : (m <= 9223372036854775807)) (PreH3 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH4 : (blocked >= (-9223372036854775808))) (PreH5 : (m >= (-9223372036854775808))) (PreH6 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH7 : (j <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((i - j) <= INT_MAX)) (PreH11 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH12 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH13 : (j >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : ((i - j) >= INT_MIN)) (PreH17 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH18 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH19 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : ((0 : Int) <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Int) (lA)) = (n + 2))) (PreH32 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH33 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH34 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH35 : (((@Zlength Int) (lP)) = (n + 2))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH40 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))

noncomputable def solver_entail_wit_10_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((0 : Int) <= (((i - j) - j) - 1)) ” &&
  “ ((((i - j) - j) - 1) < ((2 * n) + 4)) ” &&
  “ ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807) ” &&
  “ ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808)) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN) ” &&
  “ ((((i - j) - j) - 1) >= (0 : Int)) ” &&
  “ ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2))) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1)) ” &&
  “ (blocked <= 9223372036854775807) ” &&
  “ (m <= 9223372036854775807) ” &&
  “ ((Z.rem 1 m) <= 9223372036854775807) ” &&
  “ (blocked >= (-9223372036854775808)) ” &&
  “ (m >= (-9223372036854775808)) ” &&
  “ ((Z.rem 1 m) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((i - j) <= INT_MAX) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((i - j) >= INT_MIN) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1) ” &&
  “ (j < i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)

noncomputable def solver_entail_wit_10_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((0 : Int) <= (((i - j) - j) - 1)) ” &&
  “ ((((i - j) - j) - 1) < ((2 * n) + 4)) ” &&
  “ (blocked <= 9223372036854775807) ” &&
  “ (m <= 9223372036854775807) ” &&
  “ ((Z.rem 1 m) <= 9223372036854775807) ” &&
  “ (blocked >= (-9223372036854775808)) ” &&
  “ (m >= (-9223372036854775808)) ” &&
  “ ((Z.rem 1 m) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((i - j) <= INT_MAX) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((i - j) >= INT_MIN) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN) ” &&
  “ ((((i - j) - j) - 1) >= (0 : Int)) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1) ” &&
  “ (j < i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (int64Array.full P (n + 2) lP)

noncomputable def solver_entail_wit_11_1 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full P (n + 2) lP)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= i) ” &&
  “ ((0 : Int) <= (Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m)) ” &&
  “ ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m) < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ_2 = (DPQ (m) (n) ((i - 1)))) ” &&
  “ ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m) = (RowBlocked (m) (n) (i) (((j + 1) - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < (j + 1))) -> (((@Znth Int) (jj) (lBrow_2) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (int64Array.full A (n + 2) lA_2)
  ** (int64Array.full pow2 (n + 1) lpow2_2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (int64Array.full Brow (n + 2) lBrow_2)
  ** (int64Array.full P (n + 2) lP_2)
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  TT && emp 
|--
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < (j + 1))) -> (((@Znth Int) (jj) (((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow))) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ” &&
  “ ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m) = (RowBlocked (m) (n) (i) (((j + 1) - 1)))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))) = (n + 2)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m) < m) ” &&
  “ ((0 : Int) <= (Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m)) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_1_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  forall (jj : Int), (((1 <= jj) ∧ (jj < (j + 1))) -> (((@Znth Int) (jj) (((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow))) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))

noncomputable def solver_entail_wit_11_1_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m) = (RowBlocked (m) (n) (i) (((j + 1) - 1))))

noncomputable def solver_entail_wit_11_1_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (((@Zlength Int) (((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))) = (n + 2))

noncomputable def solver_entail_wit_11_1_split_goal_4 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (((@Zlength Int) (lQ)) = ((2 * n) + 4))

noncomputable def solver_entail_wit_11_1_split_goal_5 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (((@Zlength Int) (lA)) = (n + 2))

noncomputable def solver_entail_wit_11_1_split_goal_6 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m) < m)

noncomputable def solver_entail_wit_11_1_split_goal_7 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((0 : Int) <= (Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m))

noncomputable def solver_entail_wit_11_2 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full P (n + 2) lP)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= i) ” &&
  “ ((0 : Int) <= (Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m)) ” &&
  “ ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m) < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ_2 = (DPQ (m) (n) ((i - 1)))) ” &&
  “ ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m) = (RowBlocked (m) (n) (i) (((j + 1) - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < (j + 1))) -> (((@Znth Int) (jj) (lBrow_2) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (int64Array.full A (n + 2) lA_2)
  ** (int64Array.full pow2 (n + 1) lpow2_2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (int64Array.full Brow (n + 2) lBrow_2)
  ** (int64Array.full P (n + 2) lP_2)
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  TT && emp 
|--
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < (j + 1))) -> (((@Znth Int) (jj) (((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow))) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ” &&
  “ ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m) = (RowBlocked (m) (n) (i) (((j + 1) - 1)))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))) = (n + 2)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m) < m) ” &&
  “ ((0 : Int) <= (Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m)) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_2_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  forall (jj : Int), (((1 <= jj) ∧ (jj < (j + 1))) -> (((@Znth Int) (jj) (((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow))) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))

noncomputable def solver_entail_wit_11_2_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m) = (RowBlocked (m) (n) (i) (((j + 1) - 1))))

noncomputable def solver_entail_wit_11_2_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (((@Zlength Int) (((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))) = (n + 2))

noncomputable def solver_entail_wit_11_2_split_goal_4 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (((@Zlength Int) (lQ)) = ((2 * n) + 4))

noncomputable def solver_entail_wit_11_2_split_goal_5 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (((@Zlength Int) (lA)) = (n + 2))

noncomputable def solver_entail_wit_11_2_split_goal_6 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m) < m)

noncomputable def solver_entail_wit_11_2_split_goal_7 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((0 : Int) <= (Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m))

noncomputable def solver_entail_wit_11_3 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full P (n + 2) lP)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= i) ” &&
  “ ((0 : Int) <= (Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)) (0 : Int))) m)) ” &&
  “ ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)) (0 : Int))) m) < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ_2 = (DPQ (m) (n) ((i - 1)))) ” &&
  “ ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)) (0 : Int))) m) = (RowBlocked (m) (n) (i) (((j + 1) - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < (j + 1))) -> (((@Znth Int) (jj) (lBrow_2) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (int64Array.full A (n + 2) lA_2)
  ** (int64Array.full pow2 (n + 1) lpow2_2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (int64Array.full Brow (n + 2) lBrow_2)
  ** (int64Array.full P (n + 2) lP_2)
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  TT && emp 
|--
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < (j + 1))) -> (((@Znth Int) (jj) (((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow))) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ” &&
  “ ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)) (0 : Int))) m) = (RowBlocked (m) (n) (i) (((j + 1) - 1)))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)))) = (n + 2)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)) (0 : Int))) m) < m) ” &&
  “ ((0 : Int) <= (Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)) (0 : Int))) m)) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_3_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  forall (jj : Int), (((1 <= jj) ∧ (jj < (j + 1))) -> (((@Znth Int) (jj) (((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow))) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))

noncomputable def solver_entail_wit_11_3_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)) (0 : Int))) m) = (RowBlocked (m) (n) (i) (((j + 1) - 1))))

noncomputable def solver_entail_wit_11_3_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (((@Zlength Int) (((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)))) = (n + 2))

noncomputable def solver_entail_wit_11_3_split_goal_4 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (((@Zlength Int) (lQ)) = ((2 * n) + 4))

noncomputable def solver_entail_wit_11_3_split_goal_5 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (((@Zlength Int) (lA)) = (n + 2))

noncomputable def solver_entail_wit_11_3_split_goal_6 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)) (0 : Int))) m) < m)

noncomputable def solver_entail_wit_11_3_split_goal_7 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((0 : Int) <= (Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)) (0 : Int))) m))

noncomputable def solver_entail_wit_11_4 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full P (n + 2) lP)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= i) ” &&
  “ ((0 : Int) <= (Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)) (0 : Int))) m)) ” &&
  “ ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)) (0 : Int))) m) < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ_2 = (DPQ (m) (n) ((i - 1)))) ” &&
  “ ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)) (0 : Int))) m) = (RowBlocked (m) (n) (i) (((j + 1) - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < (j + 1))) -> (((@Znth Int) (jj) (lBrow_2) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (int64Array.full A (n + 2) lA_2)
  ** (int64Array.full pow2 (n + 1) lpow2_2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (int64Array.full Brow (n + 2) lBrow_2)
  ** (int64Array.full P (n + 2) lP_2)
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  TT && emp 
|--
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < (j + 1))) -> (((@Znth Int) (jj) (((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow))) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ” &&
  “ ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)) (0 : Int))) m) = (RowBlocked (m) (n) (i) (((j + 1) - 1)))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)))) = (n + 2)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)) (0 : Int))) m) < m) ” &&
  “ ((0 : Int) <= (Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)) (0 : Int))) m)) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_4_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  forall (jj : Int), (((1 <= jj) ∧ (jj < (j + 1))) -> (((@Znth Int) (jj) (((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow))) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))

noncomputable def solver_entail_wit_11_4_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)) (0 : Int))) m) = (RowBlocked (m) (n) (i) (((j + 1) - 1))))

noncomputable def solver_entail_wit_11_4_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (((@Zlength Int) (((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)))) = (n + 2))

noncomputable def solver_entail_wit_11_4_split_goal_4 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (((@Zlength Int) (lQ)) = ((2 * n) + 4))

noncomputable def solver_entail_wit_11_4_split_goal_5 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (((@Zlength Int) (lA)) = (n + 2))

noncomputable def solver_entail_wit_11_4_split_goal_6 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)) (0 : Int))) m) < m)

noncomputable def solver_entail_wit_11_4_split_goal_7 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((0 : Int) <= (Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)) (0 : Int))) m))

noncomputable def solver_entail_wit_12 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) ((@replace_Znth Int) (i) ((Z.rem ((Z.rem ((Znth (i - 1) lpow2 (0 : Int)) - blocked) m) + m) m)) (lA)))
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) (i))) ” &&
  “ (lQ_2 = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow_2) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (int64Array.full A (n + 2) lA_2)
  ** (int64Array.full pow2 (n + 1) lpow2_2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (int64Array.full Brow (n + 2) lBrow_2)
  ** (int64Array.full P (n + 2) lP_2)
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  TT && emp 
|--
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1)))) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) ((DPA (m) (n) (i)))) = (n + 2)) ” &&
  “ (((@replace_Znth Int) (i) ((Z.rem ((Z.rem ((Znth (i - 1) lpow2 (0 : Int)) - blocked) m) + m) m)) (lA)) = (DPA (m) (n) (i))) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))

noncomputable def solver_entail_wit_12_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (blocked = (RowBlocked (m) (n) (i) ((i - 1))))

noncomputable def solver_entail_wit_12_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (((@Zlength Int) (lQ)) = ((2 * n) + 4))

noncomputable def solver_entail_wit_12_split_goal_4 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (((@Zlength Int) ((DPA (m) (n) (i)))) = (n + 2))

noncomputable def solver_entail_wit_12_split_goal_5 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (((@replace_Znth Int) (i) ((Z.rem ((Z.rem ((Znth (i - 1) lpow2 (0 : Int)) - blocked) m) + m) m)) (lA)) = (DPA (m) (n) (i)))

noncomputable def solver_entail_wit_13 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= blocked)) (PreH8 : (blocked < m)) (PreH9 : (((@Zlength Int) (lA)) = (n + 2))) (PreH10 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH11 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH12 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH13 : (((@Zlength Int) (lP)) = (n + 2))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH15 : (lA = (DPA (m) (n) (i)))) (PreH16 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH17 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH18 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) (i))) ” &&
  “ (lQ_2 = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1)))) ” &&
  “ ((0 : Int) = (RowRun (m) (n) (i) ((0 : Int)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow_2) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ” &&
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < (0 : Int))) -> (((@Znth Int) (qq) (lP_2) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ”
  &&  (int64Array.full A (n + 2) lA_2)
  ** (int64Array.full pow2 (n + 1) lpow2_2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (int64Array.full Brow (n + 2) lBrow_2)
  ** (int64Array.full P (n + 2) lP_2)
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (blocked : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= blocked)) (PreH8 : (blocked < m)) (PreH9 : (((@Zlength Int) (lA)) = (n + 2))) (PreH10 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH11 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH12 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH13 : (((@Zlength Int) (lP)) = (n + 2))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH15 : (lA = (DPA (m) (n) (i)))) (PreH16 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH17 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH18 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  TT && emp 
|--
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < (0 : Int))) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ” &&
  “ ((0 : Int) = (RowRun (m) (n) (i) ((0 : Int)))) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ”
  &&  emp
)

noncomputable def solver_entail_wit_13_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (blocked : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= blocked)) (PreH8 : (blocked < m)) (PreH9 : (((@Zlength Int) (lA)) = (n + 2))) (PreH10 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH11 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH12 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH13 : (((@Zlength Int) (lP)) = (n + 2))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH15 : (lA = (DPA (m) (n) (i)))) (PreH16 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH17 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH18 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < (0 : Int))) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))

noncomputable def solver_entail_wit_13_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (blocked : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= blocked)) (PreH8 : (blocked < m)) (PreH9 : (((@Zlength Int) (lA)) = (n + 2))) (PreH10 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH11 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH12 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH13 : (((@Zlength Int) (lP)) = (n + 2))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH15 : (lA = (DPA (m) (n) (i)))) (PreH16 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH17 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH18 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  ((0 : Int) = (RowRun (m) (n) (i) ((0 : Int))))

noncomputable def solver_entail_wit_13_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (blocked : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= blocked)) (PreH8 : (blocked < m)) (PreH9 : (((@Zlength Int) (lA)) = (n + 2))) (PreH10 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH11 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH12 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH13 : (((@Zlength Int) (lP)) = (n + 2))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH15 : (lA = (DPA (m) (n) (i)))) (PreH16 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH17 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH18 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (((@Zlength Int) (lQ)) = ((2 * n) + 4))

noncomputable def solver_entail_wit_13_split_goal_4 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (blocked : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= blocked)) (PreH8 : (blocked < m)) (PreH9 : (((@Zlength Int) (lA)) = (n + 2))) (PreH10 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH11 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH12 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH13 : (((@Zlength Int) (lP)) = (n + 2))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH15 : (lA = (DPA (m) (n) (i)))) (PreH16 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH17 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH18 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (((@Zlength Int) (lA)) = (n + 2))

noncomputable def solver_entail_wit_14_1 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q = (0 : Int))) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= q)) (PreH10 : (q <= (i + 1))) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full P (n + 2) ((@replace_Znth Int) (q) ((Z.rem (run + (0 : Int)) m)) (lP)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (q + 1)) ” &&
  “ ((q + 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ ((0 : Int) <= (Z.rem (run + (0 : Int)) m)) ” &&
  “ ((Z.rem (run + (0 : Int)) m) < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) (i))) ” &&
  “ (lQ_2 = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1)))) ” &&
  “ ((Z.rem (run + (0 : Int)) m) = (RowRun (m) (n) (i) ((q + 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow_2) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ” &&
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < (q + 1))) -> (((@Znth Int) (qq) (lP_2) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ”
  &&  (int64Array.full A (n + 2) lA_2)
  ** (int64Array.full pow2 (n + 1) lpow2_2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (int64Array.full Brow (n + 2) lBrow_2)
  ** (int64Array.full P (n + 2) lP_2)
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q = (0 : Int))) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= q)) (PreH10 : (q <= (i + 1))) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  TT && emp 
|--
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < (q + 1))) -> (((@Znth Int) (qq) (((@replace_Znth Int) (q) ((Z.rem (run + (0 : Int)) m)) (lP))) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ” &&
  “ ((Z.rem (run + (0 : Int)) m) = (RowRun (m) (n) (i) (((0 : Int) + 1)))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((0 : Int)) ((Z.rem (run + (0 : Int)) m)) (lP)))) = (n + 2)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ ((Z.rem (run + (0 : Int)) m) < m) ” &&
  “ ((0 : Int) <= (Z.rem (run + (0 : Int)) m)) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_1_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q = (0 : Int))) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= q)) (PreH10 : (q <= (i + 1))) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < (q + 1))) -> (((@Znth Int) (qq) (((@replace_Znth Int) (q) ((Z.rem (run + (0 : Int)) m)) (lP))) ((0 : Int))) = (RowP (m) (n) (i) (qq))))

noncomputable def solver_entail_wit_14_1_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q = (0 : Int))) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= q)) (PreH10 : (q <= (i + 1))) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  ((Z.rem (run + (0 : Int)) m) = (RowRun (m) (n) (i) (((0 : Int) + 1))))

noncomputable def solver_entail_wit_14_1_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q = (0 : Int))) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= q)) (PreH10 : (q <= (i + 1))) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (((@Zlength Int) (((@replace_Znth Int) ((0 : Int)) ((Z.rem (run + (0 : Int)) m)) (lP)))) = (n + 2))

noncomputable def solver_entail_wit_14_1_split_goal_4 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q = (0 : Int))) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= q)) (PreH10 : (q <= (i + 1))) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (((@Zlength Int) (lQ)) = ((2 * n) + 4))

noncomputable def solver_entail_wit_14_1_split_goal_5 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q = (0 : Int))) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= q)) (PreH10 : (q <= (i + 1))) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (((@Zlength Int) (lA)) = (n + 2))

noncomputable def solver_entail_wit_14_1_split_goal_6 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q = (0 : Int))) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= q)) (PreH10 : (q <= (i + 1))) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  ((Z.rem (run + (0 : Int)) m) < m)

noncomputable def solver_entail_wit_14_1_split_goal_7 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q = (0 : Int))) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= q)) (PreH10 : (q <= (i + 1))) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  ((0 : Int) <= (Z.rem (run + (0 : Int)) m))

noncomputable def solver_entail_wit_14_2 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q < i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full P (n + 2) ((@replace_Znth Int) (q) ((Z.rem (run + (Znth q lBrow (0 : Int))) m)) (lP)))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (q + 1)) ” &&
  “ ((q + 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ ((0 : Int) <= (Z.rem (run + (Znth q lBrow (0 : Int))) m)) ” &&
  “ ((Z.rem (run + (Znth q lBrow (0 : Int))) m) < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) (i))) ” &&
  “ (lQ_2 = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1)))) ” &&
  “ ((Z.rem (run + (Znth q lBrow (0 : Int))) m) = (RowRun (m) (n) (i) ((q + 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow_2) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ” &&
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < (q + 1))) -> (((@Znth Int) (qq) (lP_2) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ”
  &&  (int64Array.full A (n + 2) lA_2)
  ** (int64Array.full pow2 (n + 1) lpow2_2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (int64Array.full Brow (n + 2) lBrow_2)
  ** (int64Array.full P (n + 2) lP_2)
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q < i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  TT && emp 
|--
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < (q + 1))) -> (((@Znth Int) (qq) (((@replace_Znth Int) (q) ((Z.rem (run + (Znth q lBrow (0 : Int))) m)) (lP))) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ” &&
  “ ((Z.rem (run + (Znth q lBrow (0 : Int))) m) = (RowRun (m) (n) (i) ((q + 1)))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (q) ((Z.rem (run + (Znth q lBrow (0 : Int))) m)) (lP)))) = (n + 2)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ ((Z.rem (run + (Znth q lBrow (0 : Int))) m) < m) ” &&
  “ ((0 : Int) <= (Z.rem (run + (Znth q lBrow (0 : Int))) m)) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_2_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q < i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < (q + 1))) -> (((@Znth Int) (qq) (((@replace_Znth Int) (q) ((Z.rem (run + (Znth q lBrow (0 : Int))) m)) (lP))) ((0 : Int))) = (RowP (m) (n) (i) (qq))))

noncomputable def solver_entail_wit_14_2_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q < i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  ((Z.rem (run + (Znth q lBrow (0 : Int))) m) = (RowRun (m) (n) (i) ((q + 1))))

noncomputable def solver_entail_wit_14_2_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q < i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (((@Zlength Int) (((@replace_Znth Int) (q) ((Z.rem (run + (Znth q lBrow (0 : Int))) m)) (lP)))) = (n + 2))

noncomputable def solver_entail_wit_14_2_split_goal_4 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q < i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (((@Zlength Int) (lQ)) = ((2 * n) + 4))

noncomputable def solver_entail_wit_14_2_split_goal_5 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q < i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (((@Zlength Int) (lA)) = (n + 2))

noncomputable def solver_entail_wit_14_2_split_goal_6 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q < i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  ((Z.rem (run + (Znth q lBrow (0 : Int))) m) < m)

noncomputable def solver_entail_wit_14_2_split_goal_7 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q < i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  ((0 : Int) <= (Z.rem (run + (Znth q lBrow (0 : Int))) m))

noncomputable def solver_entail_wit_14_3 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q >= i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full P (n + 2) ((@replace_Znth Int) (q) ((Z.rem (run + (Znth i lA (0 : Int))) m)) (lP)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (q + 1)) ” &&
  “ ((q + 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ ((0 : Int) <= (Z.rem (run + (Znth i lA (0 : Int))) m)) ” &&
  “ ((Z.rem (run + (Znth i lA (0 : Int))) m) < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) (i))) ” &&
  “ (lQ_2 = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1)))) ” &&
  “ ((Z.rem (run + (Znth i lA (0 : Int))) m) = (RowRun (m) (n) (i) ((q + 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow_2) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ” &&
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < (q + 1))) -> (((@Znth Int) (qq) (lP_2) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ”
  &&  (int64Array.full A (n + 2) lA_2)
  ** (int64Array.full pow2 (n + 1) lpow2_2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (int64Array.full Brow (n + 2) lBrow_2)
  ** (int64Array.full P (n + 2) lP_2)
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q >= i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  TT && emp 
|--
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < (q + 1))) -> (((@Znth Int) (qq) (((@replace_Znth Int) (q) ((Z.rem (run + (Znth i lA (0 : Int))) m)) (lP))) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ” &&
  “ ((Z.rem (run + (Znth i lA (0 : Int))) m) = (RowRun (m) (n) (i) ((q + 1)))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (q) ((Z.rem (run + (Znth i lA (0 : Int))) m)) (lP)))) = (n + 2)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ ((Z.rem (run + (Znth i lA (0 : Int))) m) < m) ” &&
  “ ((0 : Int) <= (Z.rem (run + (Znth i lA (0 : Int))) m)) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_3_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q >= i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < (q + 1))) -> (((@Znth Int) (qq) (((@replace_Znth Int) (q) ((Z.rem (run + (Znth i lA (0 : Int))) m)) (lP))) ((0 : Int))) = (RowP (m) (n) (i) (qq))))

noncomputable def solver_entail_wit_14_3_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q >= i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  ((Z.rem (run + (Znth i lA (0 : Int))) m) = (RowRun (m) (n) (i) ((q + 1))))

noncomputable def solver_entail_wit_14_3_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q >= i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (((@Zlength Int) (((@replace_Znth Int) (q) ((Z.rem (run + (Znth i lA (0 : Int))) m)) (lP)))) = (n + 2))

noncomputable def solver_entail_wit_14_3_split_goal_4 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q >= i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (((@Zlength Int) (lQ)) = ((2 * n) + 4))

noncomputable def solver_entail_wit_14_3_split_goal_5 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q >= i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (((@Zlength Int) (lA)) = (n + 2))

noncomputable def solver_entail_wit_14_3_split_goal_6 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q >= i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  ((Z.rem (run + (Znth i lA (0 : Int))) m) < m)

noncomputable def solver_entail_wit_14_3_split_goal_7 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q >= i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  ((0 : Int) <= (Z.rem (run + (Znth i lA (0 : Int))) m))

noncomputable def solver_entail_wit_15 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= q)) (PreH9 : (q <= (i + 1))) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : ((0 : Int) <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH23 : (run = (RowRun (m) (n) (i) (q)))) (PreH24 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ ((0 : Int) <= run) ” &&
  “ (run < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) (i))) ” &&
  “ (lQ_2 = (QPartial (m) (n) (i) ((0 : Int)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1)))) ” &&
  “ (run = (RowRun (m) (n) (i) ((i + 1)))) ” &&
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP_2) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ”
  &&  (int64Array.full A (n + 2) lA_2)
  ** (int64Array.full pow2 (n + 1) lpow2_2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (int64Array.full Brow (n + 2) lBrow_2)
  ** (int64Array.full P (n + 2) lP_2)
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= q)) (PreH9 : (q <= (i + 1))) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : ((0 : Int) <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH23 : (run = (RowRun (m) (n) (i) (q)))) (PreH24 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  TT && emp 
|--
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ” &&
  “ (run = (RowRun (m) (n) (i) ((i + 1)))) ” &&
  “ (((@Zlength Int) ((QPartial (m) (n) (i) ((0 : Int))))) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (lQ = (QPartial (m) (n) (i) ((0 : Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_15_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= q)) (PreH9 : (q <= (i + 1))) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : ((0 : Int) <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH23 : (run = (RowRun (m) (n) (i) (q)))) (PreH24 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))

noncomputable def solver_entail_wit_15_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= q)) (PreH9 : (q <= (i + 1))) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : ((0 : Int) <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH23 : (run = (RowRun (m) (n) (i) (q)))) (PreH24 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (run = (RowRun (m) (n) (i) ((i + 1))))

noncomputable def solver_entail_wit_15_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= q)) (PreH9 : (q <= (i + 1))) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : ((0 : Int) <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH23 : (run = (RowRun (m) (n) (i) (q)))) (PreH24 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (((@Zlength Int) ((QPartial (m) (n) (i) ((0 : Int))))) = ((2 * n) + 4))

noncomputable def solver_entail_wit_15_split_goal_4 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= q)) (PreH9 : (q <= (i + 1))) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : ((0 : Int) <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH23 : (run = (RowRun (m) (n) (i) (q)))) (PreH24 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (((@Zlength Int) (lA)) = (n + 2))

noncomputable def solver_entail_wit_15_split_goal_5 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (q > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= q)) (PreH9 : (q <= (i + 1))) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : ((0 : Int) <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH23 : (run = (RowRun (m) (n) (i) (q)))) (PreH24 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (lQ = (QPartial (m) (n) (i) ((0 : Int))))

noncomputable def solver_entail_wit_16 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (t >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= t)) (PreH9 : (t <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : ((0 : Int) <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH23 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH24 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ ((0 : Int) <= run) ” &&
  “ (run < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) (i))) ” &&
  “ (lQ_2 = (DPQ (m) (n) (i))) ”
  &&  (int64Array.full A (n + 2) lA_2)
  ** (int64Array.full pow2 (n + 1) lpow2_2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (int64Array.full Brow (n + 2) lBrow_2)
  ** (int64Array.full P (n + 2) lP_2)
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (t >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= t)) (PreH9 : (t <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : ((0 : Int) <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH23 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH24 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  TT && emp 
|--
  “ (((@Zlength Int) ((DPQ (m) (n) (i)))) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (lQ = (DPQ (m) (n) (i))) ”
  &&  emp
)

noncomputable def solver_entail_wit_16_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (t >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= t)) (PreH9 : (t <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : ((0 : Int) <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH23 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH24 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (((@Zlength Int) ((DPQ (m) (n) (i)))) = ((2 * n) + 4))

noncomputable def solver_entail_wit_16_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (t >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= t)) (PreH9 : (t <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : ((0 : Int) <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH23 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH24 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (((@Zlength Int) (lA)) = (n + 2))

noncomputable def solver_entail_wit_16_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (t >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= t)) (PreH9 : (t <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : ((0 : Int) <= run)) (PreH13 : (run < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) (i)))) (PreH21 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH23 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH24 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (lQ = (DPQ (m) (n) (i)))

noncomputable def solver_entail_wit_17 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((i + t) <= (2 * n))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= t)) (PreH10 : (t <= i)) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full Q ((2 * n) + 4) ((@replace_Znth Int) ((i + t)) ((Z.rem ((Znth (i + t) lQ (0 : Int)) + (Znth t lP (0 : Int))) m)) (lQ)))
  ** (int64Array.full P (n + 2) lP)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Brow (n + 2) lBrow)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ ((0 : Int) <= run) ” &&
  “ (run < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) (i))) ” &&
  “ (lQ_2 = (QPartial (m) (n) (i) ((t + 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1)))) ” &&
  “ (run = (RowRun (m) (n) (i) ((i + 1)))) ” &&
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP_2) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ”
  &&  (int64Array.full A (n + 2) lA_2)
  ** (int64Array.full pow2 (n + 1) lpow2_2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (int64Array.full Brow (n + 2) lBrow_2)
  ** (int64Array.full P (n + 2) lP_2)
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : ((i + t) <= (2 * n))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= t)) (PreH10 : (t <= i)) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  TT && emp 
|--
  “ (((@Zlength Int) ((QPartial (m) (n) (i) ((t + 1))))) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@replace_Znth Int) ((i + t)) ((Z.rem ((Znth (i + t) lQ (0 : Int)) + (Znth t lP (0 : Int))) m)) (lQ)) = (QPartial (m) (n) (i) ((t + 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_17_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : ((i + t) <= (2 * n))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= t)) (PreH10 : (t <= i)) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (((@Zlength Int) ((QPartial (m) (n) (i) ((t + 1))))) = ((2 * n) + 4))

noncomputable def solver_entail_wit_17_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : ((i + t) <= (2 * n))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= t)) (PreH10 : (t <= i)) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (((@Zlength Int) (lA)) = (n + 2))

noncomputable def solver_entail_wit_17_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : ((i + t) <= (2 * n))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= t)) (PreH10 : (t <= i)) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (((@replace_Znth Int) ((i + t)) ((Z.rem ((Znth (i + t) lQ (0 : Int)) + (Znth t lP (0 : Int))) m)) (lQ)) = (QPartial (m) (n) (i) ((t + 1))))

noncomputable def solver_entail_wit_18 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= blocked)) (PreH8 : (blocked < m)) (PreH9 : ((0 : Int) <= run)) (PreH10 : (run < m)) (PreH11 : (((@Zlength Int) (lA)) = (n + 2))) (PreH12 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH13 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH14 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH15 : (((@Zlength Int) (lP)) = (n + 2))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH17 : (lA = (DPA (m) (n) (i)))) (PreH18 : (lQ = (DPQ (m) (n) (i)))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) (((i + 1) - 1)))) ” &&
  “ (lQ_2 = (DPQ (m) (n) (((i + 1) - 1)))) ”
  &&  (int64Array.full A (n + 2) lA_2)
  ** (int64Array.full pow2 (n + 1) lpow2_2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (int64Array.full Brow (n + 2) lBrow_2)
  ** (int64Array.full P (n + 2) lP_2)
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= blocked)) (PreH8 : (blocked < m)) (PreH9 : ((0 : Int) <= run)) (PreH10 : (run < m)) (PreH11 : (((@Zlength Int) (lA)) = (n + 2))) (PreH12 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH13 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH14 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH15 : (((@Zlength Int) (lP)) = (n + 2))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH17 : (lA = (DPA (m) (n) (i)))) (PreH18 : (lQ = (DPQ (m) (n) (i)))) ,
  TT && emp 
|--
  “ (((@Zlength Int) ((DPQ (m) (n) (((i + 1) - 1))))) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) ((DPA (m) (n) (((i + 1) - 1))))) = (n + 2)) ” &&
  “ (lA = (DPA (m) (n) (((i + 1) - 1)))) ” &&
  “ (lQ = (DPQ (m) (n) (((i + 1) - 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_18_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= blocked)) (PreH8 : (blocked < m)) (PreH9 : ((0 : Int) <= run)) (PreH10 : (run < m)) (PreH11 : (((@Zlength Int) (lA)) = (n + 2))) (PreH12 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH13 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH14 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH15 : (((@Zlength Int) (lP)) = (n + 2))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH17 : (lA = (DPA (m) (n) (i)))) (PreH18 : (lQ = (DPQ (m) (n) (i)))) ,
  (((@Zlength Int) ((DPQ (m) (n) (((i + 1) - 1))))) = ((2 * n) + 4))

noncomputable def solver_entail_wit_18_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= blocked)) (PreH8 : (blocked < m)) (PreH9 : ((0 : Int) <= run)) (PreH10 : (run < m)) (PreH11 : (((@Zlength Int) (lA)) = (n + 2))) (PreH12 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH13 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH14 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH15 : (((@Zlength Int) (lP)) = (n + 2))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH17 : (lA = (DPA (m) (n) (i)))) (PreH18 : (lQ = (DPQ (m) (n) (i)))) ,
  (((@Zlength Int) ((DPA (m) (n) (((i + 1) - 1))))) = (n + 2))

noncomputable def solver_entail_wit_18_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= blocked)) (PreH8 : (blocked < m)) (PreH9 : ((0 : Int) <= run)) (PreH10 : (run < m)) (PreH11 : (((@Zlength Int) (lA)) = (n + 2))) (PreH12 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH13 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH14 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH15 : (((@Zlength Int) (lP)) = (n + 2))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH17 : (lA = (DPA (m) (n) (i)))) (PreH18 : (lQ = (DPQ (m) (n) (i)))) ,
  (lA = (DPA (m) (n) (((i + 1) - 1))))

noncomputable def solver_entail_wit_18_split_goal_4 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (blocked : Int) (run : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= blocked)) (PreH8 : (blocked < m)) (PreH9 : ((0 : Int) <= run)) (PreH10 : (run < m)) (PreH11 : (((@Zlength Int) (lA)) = (n + 2))) (PreH12 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH13 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH14 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH15 : (((@Zlength Int) (lP)) = (n + 2))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH17 : (lA = (DPA (m) (n) (i)))) (PreH18 : (lQ = (DPQ (m) (n) (i)))) ,
  (lQ = (DPQ (m) (n) (((i + 1) - 1))))

noncomputable def solver_entail_wit_19 : Prop :=
  (
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH10 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH11 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH12 : (((@Zlength Int) (lP)) = (n + 2))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH14 : (lA = (DPA (m) (n) ((i - 1))))) (PreH15 : (lQ = (DPQ (m) (n) ((i - 1))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  EX lA_2 : (List Int), EX lQ_2 : (List Int), EX lpow2_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int), EX cA : (List (Option Int)), EX cQ : (List (Option Int)), EX cpow2 : (List (Option Int)), EX cBrow : (List (Option Int)), EX cP : (List (Option Int)),
  “ (i = (n + 1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ (lA_2 = (DPA (m) (n) (n))) ” &&
  “ ((Znth n lA (0 : Int)) = ((@Znth Int) (n) (lA_2) ((0 : Int)))) ” &&
  “ (Spec n m (Znth n lA (0 : Int))) ” &&
  “ (cA = (SomeList (lA_2))) ” &&
  “ (cQ = (SomeList (lQ_2))) ” &&
  “ (cpow2 = (SomeListUndefTail (lpow2_2))) ” &&
  “ (cBrow = (SomeList (lBrow_2))) ” &&
  “ (cP = (SomeList (lP_2))) ” &&
  “ (((@Zlength (Option Int)) (cA)) = (n + 2)) ” &&
  “ (((@Zlength (Option Int)) (cQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength (Option Int)) (cpow2)) = (n + 2)) ” &&
  “ (((@Zlength (Option Int)) (cBrow)) = (n + 2)) ” &&
  “ (((@Zlength (Option Int)) (cP)) = (n + 2)) ”
  &&  (int64Array.mixed_full A ((@Zlength (Option Int)) (cA)) cA)
  ** (int64Array.mixed_full Q ((@Zlength (Option Int)) (cQ)) cQ)
  ** (int64Array.mixed_full pow2 ((@Zlength (Option Int)) (cpow2)) cpow2)
  ** (int64Array.mixed_full Brow ((@Zlength (Option Int)) (cBrow)) cBrow)
  ** (int64Array.mixed_full P ((@Zlength (Option Int)) (cP)) cP)
) ∨
(
forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH10 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH11 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH12 : (((@Zlength Int) (lP)) = (n + 2))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH14 : (lA = (DPA (m) (n) ((i - 1))))) (PreH15 : (lQ = (DPQ (m) (n) ((i - 1))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  EX lQ_2 : (List Int), EX lpow2_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (i = (n + 1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (((@Zlength Int) ((DPA (m) (n) (n)))) = (n + 2)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ ((Znth n lA (0 : Int)) = ((@Znth Int) (n) ((DPA (m) (n) (n))) ((0 : Int)))) ” &&
  “ (Spec n m (Znth n lA (0 : Int))) ” &&
  “ (((@Zlength (Option Int)) ((SomeList ((DPA (m) (n) (n)))))) = (n + 2)) ” &&
  “ (((@Zlength (Option Int)) ((SomeList (lQ_2)))) = ((2 * n) + 4)) ” &&
  “ (((@Zlength (Option Int)) ((SomeListUndefTail (lpow2_2)))) = (n + 2)) ” &&
  “ (((@Zlength (Option Int)) ((SomeList (lBrow_2)))) = (n + 2)) ” &&
  “ (((@Zlength (Option Int)) ((SomeList (lP_2)))) = (n + 2)) ”
  &&  (int64Array.mixed_full A ((@Zlength (Option Int)) ((SomeList ((DPA (m) (n) (n)))))) (SomeList ((DPA (m) (n) (n)))))
  ** (int64Array.mixed_full Q ((@Zlength (Option Int)) ((SomeList (lQ_2)))) (SomeList (lQ_2)))
  ** (int64Array.mixed_full pow2 ((@Zlength (Option Int)) ((SomeListUndefTail (lpow2_2)))) (SomeListUndefTail (lpow2_2)))
  ** (int64Array.mixed_full Brow ((@Zlength (Option Int)) ((SomeList (lBrow_2)))) (SomeList (lBrow_2)))
  ** (int64Array.mixed_full P ((@Zlength (Option Int)) ((SomeList (lP_2)))) (SomeList (lP_2)))
)

noncomputable def solver_return_wit_1 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (cA : (List (Option Int))) (cQ : (List (Option Int))) (cpow2 : (List (Option Int))) (cBrow : (List (Option Int))) (cP : (List (Option Int))) (i : Int) (ans : Int) ,
forall (PreH1 : (i = (n + 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (((@Zlength Int) (lA)) = (n + 2))) (PreH7 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH8 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (DPA (m) (n) (n)))) (PreH12 : (ans = ((@Znth Int) (n) (lA) ((0 : Int))))) (PreH13 : (Spec n m ans)) (PreH14 : (cA = (SomeList (lA)))) (PreH15 : (cQ = (SomeList (lQ)))) (PreH16 : (cpow2 = (SomeListUndefTail (lpow2)))) (PreH17 : (cBrow = (SomeList (lBrow)))) (PreH18 : (cP = (SomeList (lP)))) (PreH19 : (((@Zlength (Option Int)) (cA)) = (n + 2))) (PreH20 : (((@Zlength (Option Int)) (cQ)) = ((2 * n) + 4))) (PreH21 : (((@Zlength (Option Int)) (cpow2)) = (n + 2))) (PreH22 : (((@Zlength (Option Int)) (cBrow)) = (n + 2))) (PreH23 : (((@Zlength (Option Int)) (cP)) = (n + 2))) ,
  TT && emp 
|--
  “ (Spec n m ans) ”
  &&  emp

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  TT && emp 
|--
  “ ((0 : Int) <= (n + 2)) ” &&
  “ (((n + 2) * sizeof(INT64)) = ((n + 2) * 8)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ”
  &&  emp

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  (int64Array.undef_full retval (n + 2))
|--
  “ ((0 : Int) <= ((2 * n) + 4)) ” &&
  “ ((((2 * n) + 4) * sizeof(INT64)) = (((2 * n) + 4) * 8)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ”
  &&  (int64Array.undef_full retval (n + 2))

noncomputable def solver_partial_solve_wit_3 : Prop :=
  forall (n : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  (int64Array.undef_full retval_2 ((2 * n) + 4))
  ** (int64Array.undef_full retval (n + 2))
|--
  “ ((0 : Int) <= (n + 2)) ” &&
  “ (((n + 2) * sizeof(INT64)) = ((n + 2) * 8)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ”
  &&  (int64Array.undef_full retval_2 ((2 * n) + 4))
  ** (int64Array.undef_full retval (n + 2))

noncomputable def solver_partial_solve_wit_4 : Prop :=
  forall (n : Int) (m : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  (int64Array.undef_full retval_3 (n + 2))
  ** (int64Array.undef_full retval_2 ((2 * n) + 4))
  ** (int64Array.undef_full retval (n + 2))
|--
  “ ((0 : Int) <= (n + 2)) ” &&
  “ (((n + 2) * sizeof(INT64)) = ((n + 2) * 8)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ”
  &&  (int64Array.undef_full retval_3 (n + 2))
  ** (int64Array.undef_full retval_2 ((2 * n) + 4))
  ** (int64Array.undef_full retval (n + 2))

noncomputable def solver_partial_solve_wit_5 : Prop :=
  forall (n : Int) (m : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) (retval_4 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 5000)) (PreH3 : (10 <= m)) (PreH4 : (m <= 1000000000)) ,
  (int64Array.undef_full retval_4 (n + 2))
  ** (int64Array.undef_full retval_3 (n + 2))
  ** (int64Array.undef_full retval_2 ((2 * n) + 4))
  ** (int64Array.undef_full retval (n + 2))
|--
  “ ((0 : Int) <= (n + 2)) ” &&
  “ (((n + 2) * sizeof(INT64)) = ((n + 2) * 8)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ”
  &&  (int64Array.undef_full retval_4 (n + 2))
  ** (int64Array.undef_full retval_3 (n + 2))
  ** (int64Array.undef_full retval_2 ((2 * n) + 4))
  ** (int64Array.undef_full retval (n + 2))

noncomputable def solver_partial_solve_wit_6 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i < (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  (int64Array.full A i lA)
  ** (int64Array.undef_seg A i (n + 2))
  ** (int64Array.full Brow i lBrow)
  ** (int64Array.undef_seg Brow i (n + 2))
  ** (int64Array.full P i lP)
  ** (int64Array.undef_seg P i (n + 2))
  ** (int64Array.undef_full Q ((2 * n) + 4))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  “ (i < (n + 2)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n + 2)) ” &&
  “ (((@Zlength Int) (lA)) = i) ” &&
  “ (((@Zlength Int) (lBrow)) = i) ” &&
  “ (((@Zlength Int) (lP)) = i) ” &&
  “ (lA = (Zeros (i))) ” &&
  “ (lBrow = (Zeros (i))) ” &&
  “ (lP = (Zeros (i))) ”
  &&  (((A + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg A (i + 1) (n + 2))
  ** (int64Array.full A i lA)
  ** (int64Array.full Brow i lBrow)
  ** (int64Array.undef_seg Brow i (n + 2))
  ** (int64Array.full P i lP)
  ** (int64Array.undef_seg P i (n + 2))
  ** (int64Array.undef_full Q ((2 * n) + 4))
  ** (int64Array.undef_full pow2 (n + 2))

noncomputable def solver_partial_solve_wit_7 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i < (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  (int64Array.full A (i + 1) (lA ++ ((0 : Int) :: (@List.nil Int))))
  ** (int64Array.undef_seg A (i + 1) (n + 2))
  ** (int64Array.full Brow i lBrow)
  ** (int64Array.undef_seg Brow i (n + 2))
  ** (int64Array.full P i lP)
  ** (int64Array.undef_seg P i (n + 2))
  ** (int64Array.undef_full Q ((2 * n) + 4))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  “ (i < (n + 2)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n + 2)) ” &&
  “ (((@Zlength Int) (lA)) = i) ” &&
  “ (((@Zlength Int) (lBrow)) = i) ” &&
  “ (((@Zlength Int) (lP)) = i) ” &&
  “ (lA = (Zeros (i))) ” &&
  “ (lBrow = (Zeros (i))) ” &&
  “ (lP = (Zeros (i))) ”
  &&  (((Brow + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg Brow (i + 1) (n + 2))
  ** (int64Array.full A (i + 1) (lA ++ ((0 : Int) :: (@List.nil Int))))
  ** (int64Array.undef_seg A (i + 1) (n + 2))
  ** (int64Array.full Brow i lBrow)
  ** (int64Array.full P i lP)
  ** (int64Array.undef_seg P i (n + 2))
  ** (int64Array.undef_full Q ((2 * n) + 4))
  ** (int64Array.undef_full pow2 (n + 2))

noncomputable def solver_partial_solve_wit_8 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i < (n + 2))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= (n + 2))) (PreH8 : (((@Zlength Int) (lA)) = i)) (PreH9 : (((@Zlength Int) (lBrow)) = i)) (PreH10 : (((@Zlength Int) (lP)) = i)) (PreH11 : (lA = (Zeros (i)))) (PreH12 : (lBrow = (Zeros (i)))) (PreH13 : (lP = (Zeros (i)))) ,
  (int64Array.full Brow (i + 1) (lBrow ++ ((0 : Int) :: (@List.nil Int))))
  ** (int64Array.undef_seg Brow (i + 1) (n + 2))
  ** (int64Array.full A (i + 1) (lA ++ ((0 : Int) :: (@List.nil Int))))
  ** (int64Array.undef_seg A (i + 1) (n + 2))
  ** (int64Array.full P i lP)
  ** (int64Array.undef_seg P i (n + 2))
  ** (int64Array.undef_full Q ((2 * n) + 4))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  “ (i < (n + 2)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n + 2)) ” &&
  “ (((@Zlength Int) (lA)) = i) ” &&
  “ (((@Zlength Int) (lBrow)) = i) ” &&
  “ (((@Zlength Int) (lP)) = i) ” &&
  “ (lA = (Zeros (i))) ” &&
  “ (lBrow = (Zeros (i))) ” &&
  “ (lP = (Zeros (i))) ”
  &&  (((P + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg P (i + 1) (n + 2))
  ** (int64Array.full Brow (i + 1) (lBrow ++ ((0 : Int) :: (@List.nil Int))))
  ** (int64Array.undef_seg Brow (i + 1) (n + 2))
  ** (int64Array.full A (i + 1) (lA ++ ((0 : Int) :: (@List.nil Int))))
  ** (int64Array.undef_seg A (i + 1) (n + 2))
  ** (int64Array.full P i lP)
  ** (int64Array.undef_full Q ((2 * n) + 4))
  ** (int64Array.undef_full pow2 (n + 2))

noncomputable def solver_partial_solve_wit_9 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i < ((2 * n) + 4))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((2 * n) + 4))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
  ** (int64Array.full Q i lQ)
  ** (int64Array.undef_seg Q i ((2 * n) + 4))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  “ (i < ((2 * n) + 4)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ (lA = (Zeros ((n + 2)))) ” &&
  “ (lBrow = (Zeros ((n + 2)))) ” &&
  “ (lP = (Zeros ((n + 2)))) ” &&
  “ (((@Zlength Int) (lQ)) = i) ” &&
  “ (lQ = (Zeros (i))) ”
  &&  (((Q + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg Q (i + 1) ((2 * n) + 4))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
  ** (int64Array.full Q i lQ)
  ** (int64Array.undef_full pow2 (n + 2))

noncomputable def solver_partial_solve_wit_10 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i >= ((2 * n) + 4))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= ((2 * n) + 4))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = i)) (PreH15 : (lQ = (Zeros (i)))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
  ** (int64Array.full Q i lQ)
  ** (int64Array.undef_seg Q i ((2 * n) + 4))
  ** (int64Array.undef_full pow2 (n + 2))
|--
  “ (i >= ((2 * n) + 4)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ (lA = (Zeros ((n + 2)))) ” &&
  “ (lBrow = (Zeros ((n + 2)))) ” &&
  “ (lP = (Zeros ((n + 2)))) ” &&
  “ (((@Zlength Int) (lQ)) = i) ” &&
  “ (lQ = (Zeros (i))) ”
  &&  (((pow2 + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg pow2 1 (n + 2))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
  ** (int64Array.full Q i lQ)

noncomputable def solver_partial_solve_wit_11 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (lQ = (Zeros (((2 * n) + 4))))) (PreH16 : (((@Zlength Int) (lpow2)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full pow2 i lpow2)
  ** (int64Array.undef_seg pow2 i (n + 2))
|--
  “ (i <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ (lA = (Zeros ((n + 2)))) ” &&
  “ (lBrow = (Zeros ((n + 2)))) ” &&
  “ (lP = (Zeros ((n + 2)))) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (lQ = (Zeros (((2 * n) + 4)))) ” &&
  “ (((@Zlength Int) (lpow2)) = i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ”
  &&  (((pow2 + ((i - 1) * sizeof(INT64)))) # Int64 |-> ((Znth (i - 1) lpow2 (0 : Int))))
  ** (int64Array.missing_i pow2 (i - 1) (0 : Int) i lpow2)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.undef_seg pow2 i (n + 2))

noncomputable def solver_partial_solve_wit_12 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (i : Int) (A : Int) (Brow : Int) (P : Int) (Q : Int) (pow2 : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (Zeros ((n + 2))))) (PreH12 : (lBrow = (Zeros ((n + 2))))) (PreH13 : (lP = (Zeros ((n + 2))))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (lQ = (Zeros (((2 * n) + 4))))) (PreH16 : (((@Zlength Int) (lpow2)) = i)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) ,
  (int64Array.full pow2 i lpow2)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.undef_seg pow2 i (n + 2))
|--
  “ (i <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ (lA = (Zeros ((n + 2)))) ” &&
  “ (lBrow = (Zeros ((n + 2)))) ” &&
  “ (lP = (Zeros ((n + 2)))) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (lQ = (Zeros (((2 * n) + 4)))) ” &&
  “ (((@Zlength Int) (lpow2)) = i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ”
  &&  (((pow2 + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg pow2 (i + 1) (n + 2))
  ** (int64Array.full pow2 i lpow2)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
  ** (int64Array.full Q ((2 * n) + 4) lQ)

noncomputable def solver_partial_solve_wit_13 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((i - j) >= INT_MIN)) (PreH18 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH19 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH20 : (j < i)) (PreH21 : (1 <= n)) (PreH22 : (n <= 5000)) (PreH23 : (10 <= m)) (PreH24 : (m <= 1000000000)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= i)) (PreH29 : ((0 : Int) <= blocked)) (PreH30 : (blocked < m)) (PreH31 : (((@Zlength Int) (lA)) = (n + 2))) (PreH32 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH33 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH34 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH35 : (((@Zlength Int) (lP)) = (n + 2))) (PreH36 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH37 : (lA = (DPA (m) (n) ((i - 1))))) (PreH38 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH39 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH40 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2))) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1)) ” &&
  “ (blocked <= 9223372036854775807) ” &&
  “ (m <= 9223372036854775807) ” &&
  “ ((Z.rem 1 m) <= 9223372036854775807) ” &&
  “ (blocked >= (-9223372036854775808)) ” &&
  “ (m >= (-9223372036854775808)) ” &&
  “ ((Z.rem 1 m) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((i - j) <= INT_MAX) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((i - j) >= INT_MIN) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1) ” &&
  “ (j < i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((pow2 + (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) * sizeof(INT64)))) # Int64 |-> ((Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))))
  ** (int64Array.missing_i pow2 ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) (0 : Int) (n + 1) lpow2)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)

noncomputable def solver_partial_solve_wit_14 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((0 : Int) <= (((i - j) - j) - 1)) ” &&
  “ ((((i - j) - j) - 1) < ((2 * n) + 4)) ” &&
  “ ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807) ” &&
  “ ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808)) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN) ” &&
  “ ((((i - j) - j) - 1) >= (0 : Int)) ” &&
  “ ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2))) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1)) ” &&
  “ (blocked <= 9223372036854775807) ” &&
  “ (m <= 9223372036854775807) ” &&
  “ ((Z.rem 1 m) <= 9223372036854775807) ” &&
  “ (blocked >= (-9223372036854775808)) ” &&
  “ (m >= (-9223372036854775808)) ” &&
  “ ((Z.rem 1 m) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((i - j) <= INT_MAX) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((i - j) >= INT_MIN) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1) ” &&
  “ (j < i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((Q + ((((i - j) - j) - 1) * sizeof(INT64)))) # Int64 |-> ((Znth (((i - j) - j) - 1) lQ (0 : Int))))
  ** (int64Array.missing_i Q (((i - j) - j) - 1) (0 : Int) ((2 * n) + 4) lQ)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)

noncomputable def solver_partial_solve_wit_15 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((0 : Int) <= (((i - j) - j) - 1)) ” &&
  “ ((((i - j) - j) - 1) < ((2 * n) + 4)) ” &&
  “ (blocked <= 9223372036854775807) ” &&
  “ (m <= 9223372036854775807) ” &&
  “ ((Z.rem 1 m) <= 9223372036854775807) ” &&
  “ (blocked >= (-9223372036854775808)) ” &&
  “ (m >= (-9223372036854775808)) ” &&
  “ ((Z.rem 1 m) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((i - j) <= INT_MAX) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((i - j) >= INT_MIN) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN) ” &&
  “ ((((i - j) - j) - 1) >= (0 : Int)) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1) ” &&
  “ (j < i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((Q + ((((i - j) - j) - 1) * sizeof(INT64)))) # Int64 |-> ((Znth (((i - j) - j) - 1) lQ (0 : Int))))
  ** (int64Array.missing_i Q (((i - j) - j) - 1) (0 : Int) ((2 * n) + 4) lQ)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)

noncomputable def solver_partial_solve_wit_16 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((0 : Int) <= (((i - j) - j) - 1)) ” &&
  “ ((((i - j) - j) - 1) < ((2 * n) + 4)) ” &&
  “ ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807) ” &&
  “ ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808)) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN) ” &&
  “ ((((i - j) - j) - 1) >= (0 : Int)) ” &&
  “ ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2))) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1)) ” &&
  “ (blocked <= 9223372036854775807) ” &&
  “ (m <= 9223372036854775807) ” &&
  “ ((Z.rem 1 m) <= 9223372036854775807) ” &&
  “ (blocked >= (-9223372036854775808)) ” &&
  “ (m >= (-9223372036854775808)) ” &&
  “ ((Z.rem 1 m) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((i - j) <= INT_MAX) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((i - j) >= INT_MIN) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1) ” &&
  “ (j < i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((A + (j * sizeof(INT64)))) # Int64 |-> ((Znth j lA (0 : Int))))
  ** (int64Array.missing_i A j (0 : Int) (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)

noncomputable def solver_partial_solve_wit_17 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((0 : Int) <= (((i - j) - j) - 1)) ” &&
  “ ((((i - j) - j) - 1) < ((2 * n) + 4)) ” &&
  “ ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807) ” &&
  “ ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808)) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN) ” &&
  “ ((((i - j) - j) - 1) >= (0 : Int)) ” &&
  “ ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2))) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1)) ” &&
  “ (blocked <= 9223372036854775807) ” &&
  “ (m <= 9223372036854775807) ” &&
  “ ((Z.rem 1 m) <= 9223372036854775807) ” &&
  “ (blocked >= (-9223372036854775808)) ” &&
  “ (m >= (-9223372036854775808)) ” &&
  “ ((Z.rem 1 m) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((i - j) <= INT_MAX) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((i - j) >= INT_MIN) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1) ” &&
  “ (j < i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((Brow + (j * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i Brow j (0 : Int) (n + 2) lBrow)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full P (n + 2) lP)

noncomputable def solver_partial_solve_wit_18 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((0 : Int) <= (((i - j) - j) - 1)) ” &&
  “ ((((i - j) - j) - 1) < ((2 * n) + 4)) ” &&
  “ (blocked <= 9223372036854775807) ” &&
  “ (m <= 9223372036854775807) ” &&
  “ ((Z.rem 1 m) <= 9223372036854775807) ” &&
  “ (blocked >= (-9223372036854775808)) ” &&
  “ (m >= (-9223372036854775808)) ” &&
  “ ((Z.rem 1 m) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((i - j) <= INT_MAX) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((i - j) >= INT_MIN) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN) ” &&
  “ ((((i - j) - j) - 1) >= (0 : Int)) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1) ” &&
  “ (j < i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((A + (j * sizeof(INT64)))) # Int64 |-> ((Znth j lA (0 : Int))))
  ** (int64Array.missing_i A j (0 : Int) (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)

noncomputable def solver_partial_solve_wit_19 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((0 : Int) <= (((i - j) - j) - 1)) ” &&
  “ ((((i - j) - j) - 1) < ((2 * n) + 4)) ” &&
  “ (blocked <= 9223372036854775807) ” &&
  “ (m <= 9223372036854775807) ” &&
  “ ((Z.rem 1 m) <= 9223372036854775807) ” &&
  “ (blocked >= (-9223372036854775808)) ” &&
  “ (m >= (-9223372036854775808)) ” &&
  “ ((Z.rem 1 m) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((i - j) <= INT_MAX) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((i - j) >= INT_MIN) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN) ” &&
  “ ((((i - j) - j) - 1) >= (0 : Int)) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1) ” &&
  “ (j < i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((Brow + (j * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i Brow j (0 : Int) (n + 2) lBrow)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full P (n + 2) lP)

noncomputable def solver_partial_solve_wit_20 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((((i - j) - j) - 1) < (0 : Int)) ” &&
  “ ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2))) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1)) ” &&
  “ (blocked <= 9223372036854775807) ” &&
  “ (m <= 9223372036854775807) ” &&
  “ ((Z.rem 1 m) <= 9223372036854775807) ” &&
  “ (blocked >= (-9223372036854775808)) ” &&
  “ (m >= (-9223372036854775808)) ” &&
  “ ((Z.rem 1 m) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((i - j) <= INT_MAX) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((i - j) >= INT_MIN) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1) ” &&
  “ (j < i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((A + (j * sizeof(INT64)))) # Int64 |-> ((Znth j lA (0 : Int))))
  ** (int64Array.missing_i A j (0 : Int) (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)

noncomputable def solver_partial_solve_wit_21 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((((i - j) - j) - 1) < (0 : Int)) ” &&
  “ ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2))) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1)) ” &&
  “ (blocked <= 9223372036854775807) ” &&
  “ (m <= 9223372036854775807) ” &&
  “ ((Z.rem 1 m) <= 9223372036854775807) ” &&
  “ (blocked >= (-9223372036854775808)) ” &&
  “ (m >= (-9223372036854775808)) ” &&
  “ ((Z.rem 1 m) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((i - j) <= INT_MAX) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((i - j) >= INT_MIN) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1) ” &&
  “ (j < i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((Brow + (j * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i Brow j (0 : Int) (n + 2) lBrow)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full P (n + 2) lP)

noncomputable def solver_partial_solve_wit_22 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((((i - j) - j) - 1) < (0 : Int)) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1) ” &&
  “ (j < i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((A + (j * sizeof(INT64)))) # Int64 |-> ((Znth j lA (0 : Int))))
  ** (int64Array.missing_i A j (0 : Int) (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)

noncomputable def solver_partial_solve_wit_23 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((((i - j) - j) - 1) < (0 : Int)) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1) ” &&
  “ (j < i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((Brow + (j * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i Brow j (0 : Int) (n + 2) lBrow)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full P (n + 2) lP)

noncomputable def solver_partial_solve_wit_24 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807)) (PreH4 : ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808))) (PreH5 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH6 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH7 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH8 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH9 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH10 : (blocked <= 9223372036854775807)) (PreH11 : (m <= 9223372036854775807)) (PreH12 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH13 : (blocked >= (-9223372036854775808))) (PreH14 : (m >= (-9223372036854775808))) (PreH15 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((i - j) <= INT_MAX)) (PreH20 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (n >= INT_MIN)) (PreH24 : ((i - j) >= INT_MIN)) (PreH25 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH26 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH27 : (j < i)) (PreH28 : (1 <= n)) (PreH29 : (n <= 5000)) (PreH30 : (10 <= m)) (PreH31 : (m <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= i)) (PreH36 : ((0 : Int) <= blocked)) (PreH37 : (blocked < m)) (PreH38 : (((@Zlength Int) (lA)) = (n + 2))) (PreH39 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH40 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH41 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH42 : (((@Zlength Int) (lP)) = (n + 2))) (PreH43 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH44 : (lA = (DPA (m) (n) ((i - 1))))) (PreH45 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH46 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH47 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((0 : Int) <= (((i - j) - j) - 1)) ” &&
  “ ((((i - j) - j) - 1) < ((2 * n) + 4)) ” &&
  “ ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) <= 9223372036854775807) ” &&
  “ ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) >= (-9223372036854775808)) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN) ” &&
  “ ((((i - j) - j) - 1) >= (0 : Int)) ” &&
  “ ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2))) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1)) ” &&
  “ (blocked <= 9223372036854775807) ” &&
  “ (m <= 9223372036854775807) ” &&
  “ ((Z.rem 1 m) <= 9223372036854775807) ” &&
  “ (blocked >= (-9223372036854775808)) ” &&
  “ (m >= (-9223372036854775808)) ” &&
  “ ((Z.rem 1 m) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((i - j) <= INT_MAX) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((i - j) >= INT_MIN) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1) ” &&
  “ (j < i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((Brow + (j * sizeof(INT64)))) # Int64 |-> ((Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))))
  ** (int64Array.missing_i Brow j (0 : Int) (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full P (n + 2) lP)

noncomputable def solver_partial_solve_wit_25 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - j) - j) - 1))) (PreH2 : ((((i - j) - j) - 1) < ((2 * n) + 4))) (PreH3 : (blocked <= 9223372036854775807)) (PreH4 : (m <= 9223372036854775807)) (PreH5 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH6 : (blocked >= (-9223372036854775808))) (PreH7 : (m >= (-9223372036854775808))) (PreH8 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH9 : (j <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((i - j) <= INT_MAX)) (PreH13 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH14 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN)) (PreH21 : ((((i - j) - j) - 1) >= (0 : Int))) (PreH22 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH23 : (j < i)) (PreH24 : (1 <= n)) (PreH25 : (n <= 5000)) (PreH26 : (10 <= m)) (PreH27 : (m <= 1000000000)) (PreH28 : (1 <= i)) (PreH29 : (i <= n)) (PreH30 : (1 <= j)) (PreH31 : (j <= i)) (PreH32 : ((0 : Int) <= blocked)) (PreH33 : (blocked < m)) (PreH34 : (((@Zlength Int) (lA)) = (n + 2))) (PreH35 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH36 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH37 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH38 : (((@Zlength Int) (lP)) = (n + 2))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH40 : (lA = (DPA (m) (n) ((i - 1))))) (PreH41 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH42 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH43 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((0 : Int) <= (((i - j) - j) - 1)) ” &&
  “ ((((i - j) - j) - 1) < ((2 * n) + 4)) ” &&
  “ (blocked <= 9223372036854775807) ” &&
  “ (m <= 9223372036854775807) ” &&
  “ ((Z.rem 1 m) <= 9223372036854775807) ” &&
  “ (blocked >= (-9223372036854775808)) ” &&
  “ (m >= (-9223372036854775808)) ” &&
  “ ((Z.rem 1 m) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((i - j) <= INT_MAX) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((i - j) >= INT_MIN) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= INT_MIN) ” &&
  “ ((((i - j) - j) - 1) >= (0 : Int)) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1) ” &&
  “ (j < i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((Brow + (j * sizeof(INT64)))) # Int64 |-> ((Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))))
  ** (int64Array.missing_i Brow j (0 : Int) (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full P (n + 2) lP)

noncomputable def solver_partial_solve_wit_26 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2)))) (PreH3 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1))) (PreH4 : (blocked <= 9223372036854775807)) (PreH5 : (m <= 9223372036854775807)) (PreH6 : ((Z.rem 1 m) <= 9223372036854775807)) (PreH7 : (blocked >= (-9223372036854775808))) (PreH8 : (m >= (-9223372036854775808))) (PreH9 : ((Z.rem 1 m) >= (-9223372036854775808))) (PreH10 : (j <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : ((i - j) <= INT_MAX)) (PreH14 : ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX)) (PreH15 : (j >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : ((i - j) >= INT_MIN)) (PreH19 : ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN)) (PreH20 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1)) (PreH21 : (j < i)) (PreH22 : (1 <= n)) (PreH23 : (n <= 5000)) (PreH24 : (10 <= m)) (PreH25 : (m <= 1000000000)) (PreH26 : (1 <= i)) (PreH27 : (i <= n)) (PreH28 : (1 <= j)) (PreH29 : (j <= i)) (PreH30 : ((0 : Int) <= blocked)) (PreH31 : (blocked < m)) (PreH32 : (((@Zlength Int) (lA)) = (n + 2))) (PreH33 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH34 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH35 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH36 : (((@Zlength Int) (lP)) = (n + 2))) (PreH37 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH38 : (lA = (DPA (m) (n) ((i - 1))))) (PreH39 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH40 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH41 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((((i - j) - j) - 1) < (0 : Int)) ” &&
  “ ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2))) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1)) ” &&
  “ (blocked <= 9223372036854775807) ” &&
  “ (m <= 9223372036854775807) ” &&
  “ ((Z.rem 1 m) <= 9223372036854775807) ” &&
  “ (blocked >= (-9223372036854775808)) ” &&
  “ (m >= (-9223372036854775808)) ” &&
  “ ((Z.rem 1 m) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((i - j) <= INT_MAX) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((i - j) >= INT_MIN) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1) ” &&
  “ (j < i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((Brow + (j * sizeof(INT64)))) # Int64 |-> ((Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)) (0 : Int))))
  ** (int64Array.missing_i Brow j (0 : Int) (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full P (n + 2) lP)

noncomputable def solver_partial_solve_wit_27 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((((i - j) - j) - 1) < (0 : Int))) (PreH2 : (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1)) (PreH3 : (j < i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : (1 <= j)) (PreH11 : (j <= i)) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : (((@Zlength Int) (lA)) = (n + 2))) (PreH15 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH16 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH17 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH18 : (((@Zlength Int) (lP)) = (n + 2))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH20 : (lA = (DPA (m) (n) ((i - 1))))) (PreH21 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH22 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH23 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((((i - j) - j) - 1) < (0 : Int)) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < 1) ” &&
  “ (j < i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((Brow + (j * sizeof(INT64)))) # Int64 |-> ((Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)) (0 : Int))))
  ** (int64Array.missing_i Brow j (0 : Int) (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)))
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full P (n + 2) lP)

noncomputable def solver_partial_solve_wit_28 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  “ (j >= i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((pow2 + ((i - 1) * sizeof(INT64)))) # Int64 |-> ((Znth (i - 1) lpow2 (0 : Int))))
  ** (int64Array.missing_i pow2 (i - 1) (0 : Int) (n + 1) lpow2)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)

noncomputable def solver_partial_solve_wit_29 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (j : Int) (blocked : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= i)) (PreH10 : ((0 : Int) <= blocked)) (PreH11 : (blocked < m)) (PreH12 : (((@Zlength Int) (lA)) = (n + 2))) (PreH13 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH14 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH15 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH16 : (((@Zlength Int) (lP)) = (n + 2))) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH18 : (lA = (DPA (m) (n) ((i - 1))))) (PreH19 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH20 : (blocked = (RowBlocked (m) (n) (i) ((j - 1))))) (PreH21 : forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) ,
  (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  “ (j >= i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (((A + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i A i (0 : Int) (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)

noncomputable def solver_partial_solve_wit_30 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q < i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  “ (q < i) ” &&
  “ (q ≠ (0 : Int)) ” &&
  “ (q <= i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (i + 1)) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ ((0 : Int) <= run) ” &&
  “ (run < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) (i))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1)))) ” &&
  “ (run = (RowRun (m) (n) (i) (q))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ” &&
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ”
  &&  (((Brow + (q * sizeof(INT64)))) # Int64 |-> ((Znth q lBrow (0 : Int))))
  ** (int64Array.missing_i Brow q (0 : Int) (n + 2) lBrow)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full P (n + 2) lP)

noncomputable def solver_partial_solve_wit_31 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q >= i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  “ (q >= i) ” &&
  “ (q ≠ (0 : Int)) ” &&
  “ (q <= i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (i + 1)) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ ((0 : Int) <= run) ” &&
  “ (run < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) (i))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1)))) ” &&
  “ (run = (RowRun (m) (n) (i) (q))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ” &&
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ”
  &&  (((A + (i * sizeof(INT64)))) # Int64 |-> ((Znth i lA (0 : Int))))
  ** (int64Array.missing_i A i (0 : Int) (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)

noncomputable def solver_partial_solve_wit_32 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q = (0 : Int))) (PreH2 : (q <= i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= q)) (PreH10 : (q <= (i + 1))) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) (q)))) (PreH25 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH26 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  “ (q = (0 : Int)) ” &&
  “ (q <= i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (i + 1)) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ ((0 : Int) <= run) ” &&
  “ (run < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) (i))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1)))) ” &&
  “ (run = (RowRun (m) (n) (i) (q))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ” &&
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ”
  &&  (((P + (q * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i P q (0 : Int) (n + 2) lP)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)

noncomputable def solver_partial_solve_wit_33 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q < i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full P (n + 2) lP)
|--
  “ (q < i) ” &&
  “ (q ≠ (0 : Int)) ” &&
  “ (q <= i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (i + 1)) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ ((0 : Int) <= run) ” &&
  “ (run < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) (i))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1)))) ” &&
  “ (run = (RowRun (m) (n) (i) (q))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ” &&
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ”
  &&  (((P + (q * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i P q (0 : Int) (n + 2) lP)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)

noncomputable def solver_partial_solve_wit_34 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (q : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (q >= i)) (PreH2 : (q ≠ (0 : Int))) (PreH3 : (q <= i)) (PreH4 : (1 <= n)) (PreH5 : (n <= 5000)) (PreH6 : (10 <= m)) (PreH7 : (m <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= q)) (PreH11 : (q <= (i + 1))) (PreH12 : ((0 : Int) <= blocked)) (PreH13 : (blocked < m)) (PreH14 : ((0 : Int) <= run)) (PreH15 : (run < m)) (PreH16 : (((@Zlength Int) (lA)) = (n + 2))) (PreH17 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH18 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH19 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH20 : (((@Zlength Int) (lP)) = (n + 2))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH22 : (lA = (DPA (m) (n) (i)))) (PreH23 : (lQ = (DPQ (m) (n) ((i - 1))))) (PreH24 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH25 : (run = (RowRun (m) (n) (i) (q)))) (PreH26 : forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj))))) (PreH27 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  “ (q >= i) ” &&
  “ (q ≠ (0 : Int)) ” &&
  “ (q <= i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= (i + 1)) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ ((0 : Int) <= run) ” &&
  “ (run < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) (i))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1)))) ” &&
  “ (run = (RowRun (m) (n) (i) (q))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ” &&
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < q)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ”
  &&  (((P + (q * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i P q (0 : Int) (n + 2) lP)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)

noncomputable def solver_partial_solve_wit_35 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((i + t) <= (2 * n))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= t)) (PreH10 : (t <= i)) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((i + t) <= (2 * n)) ” &&
  “ (t < i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ ((0 : Int) <= run) ” &&
  “ (run < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) (i))) ” &&
  “ (lQ = (QPartial (m) (n) (i) (t))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1)))) ” &&
  “ (run = (RowRun (m) (n) (i) ((i + 1)))) ” &&
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ”
  &&  (((Q + ((i + t) * sizeof(INT64)))) # Int64 |-> ((Znth (i + t) lQ (0 : Int))))
  ** (int64Array.missing_i Q (i + t) (0 : Int) ((2 * n) + 4) lQ)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)

noncomputable def solver_partial_solve_wit_36 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((i + t) <= (2 * n))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= t)) (PreH10 : (t <= i)) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  “ ((i + t) <= (2 * n)) ” &&
  “ (t < i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ ((0 : Int) <= run) ” &&
  “ (run < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) (i))) ” &&
  “ (lQ = (QPartial (m) (n) (i) (t))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1)))) ” &&
  “ (run = (RowRun (m) (n) (i) ((i + 1)))) ” &&
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ”
  &&  (((P + (t * sizeof(INT64)))) # Int64 |-> ((Znth t lP (0 : Int))))
  ** (int64Array.missing_i P t (0 : Int) (n + 2) lP)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Brow (n + 2) lBrow)

noncomputable def solver_partial_solve_wit_37 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (t : Int) (blocked : Int) (run : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : ((i + t) <= (2 * n))) (PreH2 : (t < i)) (PreH3 : (1 <= n)) (PreH4 : (n <= 5000)) (PreH5 : (10 <= m)) (PreH6 : (m <= 1000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= t)) (PreH10 : (t <= i)) (PreH11 : ((0 : Int) <= blocked)) (PreH12 : (blocked < m)) (PreH13 : ((0 : Int) <= run)) (PreH14 : (run < m)) (PreH15 : (((@Zlength Int) (lA)) = (n + 2))) (PreH16 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH17 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH18 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH19 : (((@Zlength Int) (lP)) = (n + 2))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH21 : (lA = (DPA (m) (n) (i)))) (PreH22 : (lQ = (QPartial (m) (n) (i) (t)))) (PreH23 : (blocked = (RowBlocked (m) (n) (i) ((i - 1))))) (PreH24 : (run = (RowRun (m) (n) (i) ((i + 1))))) (PreH25 : forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq))))) ,
  (int64Array.full P (n + 2) lP)
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Brow (n + 2) lBrow)
|--
  “ ((i + t) <= (2 * n)) ” &&
  “ (t < i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ ((0 : Int) <= run) ” &&
  “ (run < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) (i))) ” &&
  “ (lQ = (QPartial (m) (n) (i) (t))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1)))) ” &&
  “ (run = (RowRun (m) (n) (i) ((i + 1)))) ” &&
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ”
  &&  (((Q + ((i + t) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i Q (i + t) (0 : Int) ((2 * n) + 4) lQ)
  ** (int64Array.full P (n + 2) lP)
  ** (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Brow (n + 2) lBrow)

noncomputable def solver_partial_solve_wit_38 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lpow2 : (List Int)) (lQ : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (i : Int) (A : Int) (pow2 : Int) (Q : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (1 <= i)) (PreH7 : (i <= (n + 1))) (PreH8 : (((@Zlength Int) (lA)) = (n + 2))) (PreH9 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH10 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH11 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH12 : (((@Zlength Int) (lP)) = (n + 2))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m))))) (PreH14 : (lA = (DPA (m) (n) ((i - 1))))) (PreH15 : (lQ = (DPQ (m) (n) ((i - 1))))) ,
  (int64Array.full A (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)
|--
  “ (i > n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ”
  &&  (((A + (n * sizeof(INT64)))) # Int64 |-> ((Znth n lA (0 : Int))))
  ** (int64Array.missing_i A n (0 : Int) (n + 2) lA)
  ** (int64Array.full pow2 (n + 1) lpow2)
  ** (int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (int64Array.full Q ((2 * n) + 4) lQ)
  ** (int64Array.full Brow (n + 2) lBrow)
  ** (int64Array.full P (n + 2) lP)

noncomputable def solver_partial_solve_wit_39 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (cA : (List (Option Int))) (cQ : (List (Option Int))) (cpow2 : (List (Option Int))) (cBrow : (List (Option Int))) (cP : (List (Option Int))) (i : Int) (ans : Int) (A : Int) (Q : Int) (pow2 : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (i = (n + 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (((@Zlength Int) (lA)) = (n + 2))) (PreH7 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH8 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (DPA (m) (n) (n)))) (PreH12 : (ans = ((@Znth Int) (n) (lA) ((0 : Int))))) (PreH13 : (Spec n m ans)) (PreH14 : (cA = (SomeList (lA)))) (PreH15 : (cQ = (SomeList (lQ)))) (PreH16 : (cpow2 = (SomeListUndefTail (lpow2)))) (PreH17 : (cBrow = (SomeList (lBrow)))) (PreH18 : (cP = (SomeList (lP)))) (PreH19 : (((@Zlength (Option Int)) (cA)) = (n + 2))) (PreH20 : (((@Zlength (Option Int)) (cQ)) = ((2 * n) + 4))) (PreH21 : (((@Zlength (Option Int)) (cpow2)) = (n + 2))) (PreH22 : (((@Zlength (Option Int)) (cBrow)) = (n + 2))) (PreH23 : (((@Zlength (Option Int)) (cP)) = (n + 2))) ,
  (int64Array.mixed_full A ((@Zlength (Option Int)) (cA)) cA)
  ** (int64Array.mixed_full Q ((@Zlength (Option Int)) (cQ)) cQ)
  ** (int64Array.mixed_full pow2 ((@Zlength (Option Int)) (cpow2)) cpow2)
  ** (int64Array.mixed_full Brow ((@Zlength (Option Int)) (cBrow)) cBrow)
  ** (int64Array.mixed_full P ((@Zlength (Option Int)) (cP)) cP)
|--
  “ ((0 : Int) <= ((@Zlength (Option Int)) ((SomeList (lA))))) ” &&
  “ (((@Zlength (Option Int)) ((SomeList (lA)))) = ((@Zlength (Option Int)) ((SomeList (lA))))) ” &&
  “ (i = (n + 1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ (lA = (DPA (m) (n) (n))) ” &&
  “ (ans = ((@Znth Int) (n) (lA) ((0 : Int)))) ” &&
  “ (Spec n m ans) ” &&
  “ (cA = (SomeList (lA))) ” &&
  “ (cQ = (SomeList (lQ))) ” &&
  “ (cpow2 = (SomeListUndefTail (lpow2))) ” &&
  “ (cBrow = (SomeList (lBrow))) ” &&
  “ (cP = (SomeList (lP))) ” &&
  “ (((@Zlength (Option Int)) (cA)) = (n + 2)) ” &&
  “ (((@Zlength (Option Int)) (cQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength (Option Int)) (cpow2)) = (n + 2)) ” &&
  “ (((@Zlength (Option Int)) (cBrow)) = (n + 2)) ” &&
  “ (((@Zlength (Option Int)) (cP)) = (n + 2)) ”
  &&  (int64Array.mixed_full A ((@Zlength (Option Int)) ((SomeList (lA)))) (SomeList (lA)))
  ** (int64Array.mixed_full Q ((@Zlength (Option Int)) (cQ)) cQ)
  ** (int64Array.mixed_full pow2 ((@Zlength (Option Int)) (cpow2)) cpow2)
  ** (int64Array.mixed_full Brow ((@Zlength (Option Int)) (cBrow)) cBrow)
  ** (int64Array.mixed_full P ((@Zlength (Option Int)) (cP)) cP)

noncomputable def solver_partial_solve_wit_40 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (cA : (List (Option Int))) (cQ : (List (Option Int))) (cpow2 : (List (Option Int))) (cBrow : (List (Option Int))) (cP : (List (Option Int))) (i : Int) (ans : Int) (Q : Int) (pow2 : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (i = (n + 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (((@Zlength Int) (lA)) = (n + 2))) (PreH7 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH8 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (DPA (m) (n) (n)))) (PreH12 : (ans = ((@Znth Int) (n) (lA) ((0 : Int))))) (PreH13 : (Spec n m ans)) (PreH14 : (cA = (SomeList (lA)))) (PreH15 : (cQ = (SomeList (lQ)))) (PreH16 : (cpow2 = (SomeListUndefTail (lpow2)))) (PreH17 : (cBrow = (SomeList (lBrow)))) (PreH18 : (cP = (SomeList (lP)))) (PreH19 : (((@Zlength (Option Int)) (cA)) = (n + 2))) (PreH20 : (((@Zlength (Option Int)) (cQ)) = ((2 * n) + 4))) (PreH21 : (((@Zlength (Option Int)) (cpow2)) = (n + 2))) (PreH22 : (((@Zlength (Option Int)) (cBrow)) = (n + 2))) (PreH23 : (((@Zlength (Option Int)) (cP)) = (n + 2))) ,
  (int64Array.mixed_full Q ((@Zlength (Option Int)) (cQ)) cQ)
  ** (int64Array.mixed_full pow2 ((@Zlength (Option Int)) (cpow2)) cpow2)
  ** (int64Array.mixed_full Brow ((@Zlength (Option Int)) (cBrow)) cBrow)
  ** (int64Array.mixed_full P ((@Zlength (Option Int)) (cP)) cP)
|--
  “ ((0 : Int) <= ((@Zlength (Option Int)) ((SomeList (lQ))))) ” &&
  “ (((@Zlength (Option Int)) ((SomeList (lQ)))) = ((@Zlength (Option Int)) ((SomeList (lQ))))) ” &&
  “ (i = (n + 1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ (lA = (DPA (m) (n) (n))) ” &&
  “ (ans = ((@Znth Int) (n) (lA) ((0 : Int)))) ” &&
  “ (Spec n m ans) ” &&
  “ (cA = (SomeList (lA))) ” &&
  “ (cQ = (SomeList (lQ))) ” &&
  “ (cpow2 = (SomeListUndefTail (lpow2))) ” &&
  “ (cBrow = (SomeList (lBrow))) ” &&
  “ (cP = (SomeList (lP))) ” &&
  “ (((@Zlength (Option Int)) (cA)) = (n + 2)) ” &&
  “ (((@Zlength (Option Int)) (cQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength (Option Int)) (cpow2)) = (n + 2)) ” &&
  “ (((@Zlength (Option Int)) (cBrow)) = (n + 2)) ” &&
  “ (((@Zlength (Option Int)) (cP)) = (n + 2)) ”
  &&  (int64Array.mixed_full Q ((@Zlength (Option Int)) ((SomeList (lQ)))) (SomeList (lQ)))
  ** (int64Array.mixed_full pow2 ((@Zlength (Option Int)) (cpow2)) cpow2)
  ** (int64Array.mixed_full Brow ((@Zlength (Option Int)) (cBrow)) cBrow)
  ** (int64Array.mixed_full P ((@Zlength (Option Int)) (cP)) cP)

noncomputable def solver_partial_solve_wit_41 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (cA : (List (Option Int))) (cQ : (List (Option Int))) (cpow2 : (List (Option Int))) (cBrow : (List (Option Int))) (cP : (List (Option Int))) (i : Int) (ans : Int) (pow2 : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (i = (n + 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (((@Zlength Int) (lA)) = (n + 2))) (PreH7 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH8 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (DPA (m) (n) (n)))) (PreH12 : (ans = ((@Znth Int) (n) (lA) ((0 : Int))))) (PreH13 : (Spec n m ans)) (PreH14 : (cA = (SomeList (lA)))) (PreH15 : (cQ = (SomeList (lQ)))) (PreH16 : (cpow2 = (SomeListUndefTail (lpow2)))) (PreH17 : (cBrow = (SomeList (lBrow)))) (PreH18 : (cP = (SomeList (lP)))) (PreH19 : (((@Zlength (Option Int)) (cA)) = (n + 2))) (PreH20 : (((@Zlength (Option Int)) (cQ)) = ((2 * n) + 4))) (PreH21 : (((@Zlength (Option Int)) (cpow2)) = (n + 2))) (PreH22 : (((@Zlength (Option Int)) (cBrow)) = (n + 2))) (PreH23 : (((@Zlength (Option Int)) (cP)) = (n + 2))) ,
  (int64Array.mixed_full pow2 ((@Zlength (Option Int)) (cpow2)) cpow2)
  ** (int64Array.mixed_full Brow ((@Zlength (Option Int)) (cBrow)) cBrow)
  ** (int64Array.mixed_full P ((@Zlength (Option Int)) (cP)) cP)
|--
  “ ((0 : Int) <= ((@Zlength (Option Int)) ((SomeListUndefTail (lpow2))))) ” &&
  “ (((@Zlength (Option Int)) ((SomeListUndefTail (lpow2)))) = ((@Zlength (Option Int)) ((SomeListUndefTail (lpow2))))) ” &&
  “ (i = (n + 1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ (lA = (DPA (m) (n) (n))) ” &&
  “ (ans = ((@Znth Int) (n) (lA) ((0 : Int)))) ” &&
  “ (Spec n m ans) ” &&
  “ (cA = (SomeList (lA))) ” &&
  “ (cQ = (SomeList (lQ))) ” &&
  “ (cpow2 = (SomeListUndefTail (lpow2))) ” &&
  “ (cBrow = (SomeList (lBrow))) ” &&
  “ (cP = (SomeList (lP))) ” &&
  “ (((@Zlength (Option Int)) (cA)) = (n + 2)) ” &&
  “ (((@Zlength (Option Int)) (cQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength (Option Int)) (cpow2)) = (n + 2)) ” &&
  “ (((@Zlength (Option Int)) (cBrow)) = (n + 2)) ” &&
  “ (((@Zlength (Option Int)) (cP)) = (n + 2)) ”
  &&  (int64Array.mixed_full pow2 ((@Zlength (Option Int)) ((SomeListUndefTail (lpow2)))) (SomeListUndefTail (lpow2)))
  ** (int64Array.mixed_full Brow ((@Zlength (Option Int)) (cBrow)) cBrow)
  ** (int64Array.mixed_full P ((@Zlength (Option Int)) (cP)) cP)

noncomputable def solver_partial_solve_wit_42 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (cA : (List (Option Int))) (cQ : (List (Option Int))) (cpow2 : (List (Option Int))) (cBrow : (List (Option Int))) (cP : (List (Option Int))) (i : Int) (ans : Int) (Brow : Int) (P : Int) ,
forall (PreH1 : (i = (n + 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (((@Zlength Int) (lA)) = (n + 2))) (PreH7 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH8 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (DPA (m) (n) (n)))) (PreH12 : (ans = ((@Znth Int) (n) (lA) ((0 : Int))))) (PreH13 : (Spec n m ans)) (PreH14 : (cA = (SomeList (lA)))) (PreH15 : (cQ = (SomeList (lQ)))) (PreH16 : (cpow2 = (SomeListUndefTail (lpow2)))) (PreH17 : (cBrow = (SomeList (lBrow)))) (PreH18 : (cP = (SomeList (lP)))) (PreH19 : (((@Zlength (Option Int)) (cA)) = (n + 2))) (PreH20 : (((@Zlength (Option Int)) (cQ)) = ((2 * n) + 4))) (PreH21 : (((@Zlength (Option Int)) (cpow2)) = (n + 2))) (PreH22 : (((@Zlength (Option Int)) (cBrow)) = (n + 2))) (PreH23 : (((@Zlength (Option Int)) (cP)) = (n + 2))) ,
  (int64Array.mixed_full Brow ((@Zlength (Option Int)) (cBrow)) cBrow)
  ** (int64Array.mixed_full P ((@Zlength (Option Int)) (cP)) cP)
|--
  “ ((0 : Int) <= ((@Zlength (Option Int)) ((SomeList (lBrow))))) ” &&
  “ (((@Zlength (Option Int)) ((SomeList (lBrow)))) = ((@Zlength (Option Int)) ((SomeList (lBrow))))) ” &&
  “ (i = (n + 1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ (lA = (DPA (m) (n) (n))) ” &&
  “ (ans = ((@Znth Int) (n) (lA) ((0 : Int)))) ” &&
  “ (Spec n m ans) ” &&
  “ (cA = (SomeList (lA))) ” &&
  “ (cQ = (SomeList (lQ))) ” &&
  “ (cpow2 = (SomeListUndefTail (lpow2))) ” &&
  “ (cBrow = (SomeList (lBrow))) ” &&
  “ (cP = (SomeList (lP))) ” &&
  “ (((@Zlength (Option Int)) (cA)) = (n + 2)) ” &&
  “ (((@Zlength (Option Int)) (cQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength (Option Int)) (cpow2)) = (n + 2)) ” &&
  “ (((@Zlength (Option Int)) (cBrow)) = (n + 2)) ” &&
  “ (((@Zlength (Option Int)) (cP)) = (n + 2)) ”
  &&  (int64Array.mixed_full Brow ((@Zlength (Option Int)) ((SomeList (lBrow)))) (SomeList (lBrow)))
  ** (int64Array.mixed_full P ((@Zlength (Option Int)) (cP)) cP)

noncomputable def solver_partial_solve_wit_43 : Prop :=
  forall (n : Int) (m : Int) (lA : (List Int)) (lQ : (List Int)) (lpow2 : (List Int)) (lBrow : (List Int)) (lP : (List Int)) (cA : (List (Option Int))) (cQ : (List (Option Int))) (cpow2 : (List (Option Int))) (cBrow : (List (Option Int))) (cP : (List (Option Int))) (i : Int) (ans : Int) (P : Int) ,
forall (PreH1 : (i = (n + 1))) (PreH2 : (1 <= n)) (PreH3 : (n <= 5000)) (PreH4 : (10 <= m)) (PreH5 : (m <= 1000000000)) (PreH6 : (((@Zlength Int) (lA)) = (n + 2))) (PreH7 : (((@Zlength Int) (lQ)) = ((2 * n) + 4))) (PreH8 : (((@Zlength Int) (lpow2)) = (n + 1))) (PreH9 : (((@Zlength Int) (lBrow)) = (n + 2))) (PreH10 : (((@Zlength Int) (lP)) = (n + 2))) (PreH11 : (lA = (DPA (m) (n) (n)))) (PreH12 : (ans = ((@Znth Int) (n) (lA) ((0 : Int))))) (PreH13 : (Spec n m ans)) (PreH14 : (cA = (SomeList (lA)))) (PreH15 : (cQ = (SomeList (lQ)))) (PreH16 : (cpow2 = (SomeListUndefTail (lpow2)))) (PreH17 : (cBrow = (SomeList (lBrow)))) (PreH18 : (cP = (SomeList (lP)))) (PreH19 : (((@Zlength (Option Int)) (cA)) = (n + 2))) (PreH20 : (((@Zlength (Option Int)) (cQ)) = ((2 * n) + 4))) (PreH21 : (((@Zlength (Option Int)) (cpow2)) = (n + 2))) (PreH22 : (((@Zlength (Option Int)) (cBrow)) = (n + 2))) (PreH23 : (((@Zlength (Option Int)) (cP)) = (n + 2))) ,
  (int64Array.mixed_full P ((@Zlength (Option Int)) (cP)) cP)
|--
  “ ((0 : Int) <= ((@Zlength (Option Int)) ((SomeList (lP))))) ” &&
  “ (((@Zlength (Option Int)) ((SomeList (lP)))) = ((@Zlength (Option Int)) ((SomeList (lP))))) ” &&
  “ (i = (n + 1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ (lA = (DPA (m) (n) (n))) ” &&
  “ (ans = ((@Znth Int) (n) (lA) ((0 : Int)))) ” &&
  “ (Spec n m ans) ” &&
  “ (cA = (SomeList (lA))) ” &&
  “ (cQ = (SomeList (lQ))) ” &&
  “ (cpow2 = (SomeListUndefTail (lpow2))) ” &&
  “ (cBrow = (SomeList (lBrow))) ” &&
  “ (cP = (SomeList (lP))) ” &&
  “ (((@Zlength (Option Int)) (cA)) = (n + 2)) ” &&
  “ (((@Zlength (Option Int)) (cQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength (Option Int)) (cpow2)) = (n + 2)) ” &&
  “ (((@Zlength (Option Int)) (cBrow)) = (n + 2)) ” &&
  “ (((@Zlength (Option Int)) (cP)) = (n + 2)) ”
  &&  (int64Array.mixed_full P ((@Zlength (Option Int)) ((SomeList (lP)))) (SomeList (lP)))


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
  proof_of_solver_safety_wit_52 : solver_safety_wit_52
  proof_of_solver_safety_wit_53 : solver_safety_wit_53
  proof_of_solver_safety_wit_56 : solver_safety_wit_56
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
  proof_of_solver_safety_wit_69 : solver_safety_wit_69
  proof_of_solver_safety_wit_71 : solver_safety_wit_71
  proof_of_solver_safety_wit_73 : solver_safety_wit_73
  proof_of_solver_safety_wit_75 : solver_safety_wit_75
  proof_of_solver_safety_wit_77 : solver_safety_wit_77
  proof_of_solver_safety_wit_79 : solver_safety_wit_79
  proof_of_solver_safety_wit_81 : solver_safety_wit_81
  proof_of_solver_safety_wit_83 : solver_safety_wit_83
  proof_of_solver_safety_wit_85 : solver_safety_wit_85
  proof_of_solver_safety_wit_87 : solver_safety_wit_87
  proof_of_solver_safety_wit_88 : solver_safety_wit_88
  proof_of_solver_safety_wit_89 : solver_safety_wit_89
  proof_of_solver_safety_wit_90 : solver_safety_wit_90
  proof_of_solver_safety_wit_91 : solver_safety_wit_91
  proof_of_solver_safety_wit_92 : solver_safety_wit_92
  proof_of_solver_safety_wit_93 : solver_safety_wit_93
  proof_of_solver_safety_wit_94 : solver_safety_wit_94
  proof_of_solver_safety_wit_95 : solver_safety_wit_95
  proof_of_solver_safety_wit_97 : solver_safety_wit_97
  proof_of_solver_safety_wit_99 : solver_safety_wit_99
  proof_of_solver_safety_wit_100 : solver_safety_wit_100
  proof_of_solver_safety_wit_101 : solver_safety_wit_101
  proof_of_solver_safety_wit_102 : solver_safety_wit_102
  proof_of_solver_safety_wit_103 : solver_safety_wit_103
  proof_of_solver_safety_wit_104 : solver_safety_wit_104
  proof_of_solver_safety_wit_105 : solver_safety_wit_105
  proof_of_solver_safety_wit_106 : solver_safety_wit_106
  proof_of_solver_safety_wit_107 : solver_safety_wit_107
  proof_of_solver_safety_wit_109 : solver_safety_wit_109
  proof_of_solver_safety_wit_111 : solver_safety_wit_111
  proof_of_solver_safety_wit_112 : solver_safety_wit_112
  proof_of_solver_safety_wit_113 : solver_safety_wit_113
  proof_of_solver_safety_wit_114 : solver_safety_wit_114
  proof_of_solver_safety_wit_115 : solver_safety_wit_115
  proof_of_solver_safety_wit_116 : solver_safety_wit_116
  proof_of_solver_safety_wit_117 : solver_safety_wit_117
  proof_of_solver_safety_wit_118 : solver_safety_wit_118
  proof_of_solver_safety_wit_119 : solver_safety_wit_119
  proof_of_solver_safety_wit_120 : solver_safety_wit_120
  proof_of_solver_safety_wit_121 : solver_safety_wit_121
  proof_of_solver_safety_wit_122 : solver_safety_wit_122
  proof_of_solver_safety_wit_123 : solver_safety_wit_123
  proof_of_solver_safety_wit_125 : solver_safety_wit_125
  proof_of_solver_safety_wit_126 : solver_safety_wit_126
  proof_of_solver_safety_wit_127 : solver_safety_wit_127
  proof_of_solver_safety_wit_128 : solver_safety_wit_128
  proof_of_solver_safety_wit_129 : solver_safety_wit_129
  proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1
  proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2
  proof_of_solver_return_wit_1 : solver_return_wit_1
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
  proof_of_solver_safety_wit_36 : solver_safety_wit_36
  proof_of_solver_safety_wit_51 : solver_safety_wit_51
  proof_of_solver_safety_wit_54 : solver_safety_wit_54
  proof_of_solver_safety_wit_55 : solver_safety_wit_55
  proof_of_solver_safety_wit_57 : solver_safety_wit_57
  proof_of_solver_safety_wit_68 : solver_safety_wit_68
  proof_of_solver_safety_wit_70 : solver_safety_wit_70
  proof_of_solver_safety_wit_72 : solver_safety_wit_72
  proof_of_solver_safety_wit_74 : solver_safety_wit_74
  proof_of_solver_safety_wit_76 : solver_safety_wit_76
  proof_of_solver_safety_wit_78 : solver_safety_wit_78
  proof_of_solver_safety_wit_80 : solver_safety_wit_80
  proof_of_solver_safety_wit_82 : solver_safety_wit_82
  proof_of_solver_safety_wit_84 : solver_safety_wit_84
  proof_of_solver_safety_wit_86 : solver_safety_wit_86
  proof_of_solver_safety_wit_96 : solver_safety_wit_96
  proof_of_solver_safety_wit_98 : solver_safety_wit_98
  proof_of_solver_safety_wit_108 : solver_safety_wit_108
  proof_of_solver_safety_wit_110 : solver_safety_wit_110
  proof_of_solver_safety_wit_124 : solver_safety_wit_124
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2 : solver_entail_wit_2
  proof_of_solver_entail_wit_3 : solver_entail_wit_3
  proof_of_solver_entail_wit_4 : solver_entail_wit_4
  proof_of_solver_entail_wit_5 : solver_entail_wit_5
  proof_of_solver_entail_wit_6 : solver_entail_wit_6
  proof_of_solver_entail_wit_7 : solver_entail_wit_7
  proof_of_solver_entail_wit_8 : solver_entail_wit_8
  proof_of_solver_entail_wit_9 : solver_entail_wit_9
  proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1
  proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2
  proof_of_solver_entail_wit_11_3 : solver_entail_wit_11_3
  proof_of_solver_entail_wit_11_4 : solver_entail_wit_11_4
  proof_of_solver_entail_wit_12 : solver_entail_wit_12
  proof_of_solver_entail_wit_13 : solver_entail_wit_13
  proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1
  proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2
  proof_of_solver_entail_wit_14_3 : solver_entail_wit_14_3
  proof_of_solver_entail_wit_15 : solver_entail_wit_15
  proof_of_solver_entail_wit_16 : solver_entail_wit_16
  proof_of_solver_entail_wit_17 : solver_entail_wit_17
  proof_of_solver_entail_wit_18 : solver_entail_wit_18
  proof_of_solver_entail_wit_19 : solver_entail_wit_19

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal
