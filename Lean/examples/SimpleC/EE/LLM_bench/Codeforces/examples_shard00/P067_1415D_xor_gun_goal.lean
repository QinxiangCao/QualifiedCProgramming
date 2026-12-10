import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P067_1415D_xor_gun_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P067_1415D_xor_gun_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P067_1415D_xor_gun_lib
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
  forall (values : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (2 <= ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (values)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ ((i + 1) < ((@Zlength Int) (values)))) -> ((Znth i values (0 : Int)) <= (Znth (i + 1) values (0 : Int))))) (PreH5 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n - 1))) (PreH8 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n values)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH6 : (1 <= i)) (PreH7 : (i <= (n - 1))) (PreH8 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "bz" ) )) # Int |->_)
  ** ((( &( "by_count" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "bx" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full a n values)
  ** ((( &( "z" ) )) # Int |-> ((Znth (i + 1) values (0 : Int))))
  ** ((( &( "y" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth (i - 1) values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "by_count" ) )) # Int |->_)
  ** ((( &( "bx" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full a n values)
  ** ((( &( "z" ) )) # Int |-> ((Znth (i + 1) values (0 : Int))))
  ** ((( &( "y" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth (i - 1) values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "bx" ) )) # Int |->_)
  ** (intArray.full a n values)
  ** ((( &( "z" ) )) # Int |-> ((Znth (i + 1) values (0 : Int))))
  ** ((( &( "y" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth (i - 1) values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "z" ) )) # Int |->_)
  ** (intArray.full a n values)
  ** ((( &( "y" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth (i - 1) values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "z" ) )) # Int |->_)
  ** (intArray.full a n values)
  ** ((( &( "y" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "x" ) )) # Int |-> ((Znth (i - 1) values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "x" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n values)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "x" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (by_count : Int) (bz : Int) (x : Int) (bx : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH6 : (1 <= i)) (PreH7 : ((i + 1) < n)) (PreH8 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH9 : (vy = (Znth i values (0 : Int)))) (PreH10 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH11 : (by_count = (0 : Int))) (PreH12 : (bz = (0 : Int))) (PreH13 : (1 <= vx)) (PreH14 : (vx <= 1000000000)) (PreH15 : (1 <= vy)) (PreH16 : (vy <= 1000000000)) (PreH17 : (1 <= vz)) (PreH18 : (vz <= 1000000000)) (PreH19 : (1 <= x)) (PreH20 : (x <= vx)) (PreH21 : ((0 : Int) <= bx)) (PreH22 : (bx <= 30)) (PreH23 : (BitScanState vx x bx)) (PreH24 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "y" ) )) # Int |-> (vy))
  ** ((( &( "z" ) )) # Int |-> (vz))
  ** ((( &( "by_count" ) )) # Int |-> (by_count))
  ** ((( &( "bz" ) )) # Int |-> (bz))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "bx" ) )) # Int |-> (bx))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (by_count : Int) (bz : Int) (x : Int) (bx : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (by_count = (0 : Int))) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : (1 <= x)) (PreH21 : (x <= vx)) (PreH22 : ((0 : Int) <= bx)) (PreH23 : (bx <= 30)) (PreH24 : (BitScanState vx x bx)) (PreH25 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "y" ) )) # Int |-> (vy))
  ** ((( &( "z" ) )) # Int |-> (vz))
  ** ((( &( "by_count" ) )) # Int |-> (by_count))
  ** ((( &( "bz" ) )) # Int |-> (bz))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "bx" ) )) # Int |-> (bx))
  ** (intArray.full a n values)
|--
  “ ((0 : Int) <= x) ” &&
  “ (1 <= 31) ” &&
  “ ((0 : Int) <= 1) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (by_count : Int) (bz : Int) (x : Int) (bx : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (by_count = (0 : Int))) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : (1 <= x)) (PreH21 : (x <= vx)) (PreH22 : ((0 : Int) <= bx)) (PreH23 : (bx <= 30)) (PreH24 : (BitScanState vx x bx)) (PreH25 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "y" ) )) # Int |-> (vy))
  ** ((( &( "z" ) )) # Int |-> (vz))
  ** ((( &( "by_count" ) )) # Int |-> (by_count))
  ** ((( &( "bz" ) )) # Int |-> (bz))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "bx" ) )) # Int |-> (bx))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (by_count : Int) (bz : Int) (x : Int) (bx : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (by_count = (0 : Int))) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : (1 <= x)) (PreH21 : (x <= vx)) (PreH22 : ((0 : Int) <= bx)) (PreH23 : (bx <= 30)) (PreH24 : (BitScanState vx x bx)) (PreH25 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "y" ) )) # Int |-> (vy))
  ** ((( &( "z" ) )) # Int |-> (vz))
  ** ((( &( "by_count" ) )) # Int |-> (by_count))
  ** ((( &( "bz" ) )) # Int |-> (bz))
  ** ((( &( "x" ) )) # Int |-> ((Z.shiftr x 1)))
  ** ((( &( "bx" ) )) # Int |-> (bx))
  ** (intArray.full a n values)
|--
  “ ((bx + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (bx + 1)) ”

noncomputable def solver_safety_wit_15 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (by_count : Int) (bz : Int) (x : Int) (bx : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (by_count = (0 : Int))) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : (1 <= x)) (PreH21 : (x <= vx)) (PreH22 : ((0 : Int) <= bx)) (PreH23 : (bx <= 30)) (PreH24 : (BitScanState vx x bx)) (PreH25 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "y" ) )) # Int |-> (vy))
  ** ((( &( "z" ) )) # Int |-> (vz))
  ** ((( &( "by_count" ) )) # Int |-> (by_count))
  ** ((( &( "bz" ) )) # Int |-> (bz))
  ** ((( &( "x" ) )) # Int |-> ((Z.shiftr x 1)))
  ** ((( &( "bx" ) )) # Int |-> (bx))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (bz : Int) (bx : Int) (y : Int) (by_count : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH6 : (1 <= i)) (PreH7 : ((i + 1) < n)) (PreH8 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH9 : (vy = (Znth i values (0 : Int)))) (PreH10 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH11 : (x = 1)) (PreH12 : (bz = (0 : Int))) (PreH13 : (1 <= vx)) (PreH14 : (vx <= 1000000000)) (PreH15 : (1 <= vy)) (PreH16 : (vy <= 1000000000)) (PreH17 : (1 <= vz)) (PreH18 : (vz <= 1000000000)) (PreH19 : ((0 : Int) <= bx)) (PreH20 : (bx <= 30)) (PreH21 : (BitScanState vx x bx)) (PreH22 : (1 <= y)) (PreH23 : (y <= vy)) (PreH24 : ((0 : Int) <= by_count)) (PreH25 : (by_count <= 30)) (PreH26 : (BitScanState vy y by_count)) (PreH27 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "z" ) )) # Int |-> (vz))
  ** ((( &( "bz" ) )) # Int |-> (bz))
  ** ((( &( "bx" ) )) # Int |-> (bx))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "by_count" ) )) # Int |-> (by_count))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_17 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (bz : Int) (bx : Int) (y : Int) (by_count : Int) ,
forall (PreH1 : (y > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (x = 1)) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : ((0 : Int) <= bx)) (PreH21 : (bx <= 30)) (PreH22 : (BitScanState vx x bx)) (PreH23 : (1 <= y)) (PreH24 : (y <= vy)) (PreH25 : ((0 : Int) <= by_count)) (PreH26 : (by_count <= 30)) (PreH27 : (BitScanState vy y by_count)) (PreH28 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "z" ) )) # Int |-> (vz))
  ** ((( &( "bz" ) )) # Int |-> (bz))
  ** ((( &( "bx" ) )) # Int |-> (bx))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "by_count" ) )) # Int |-> (by_count))
  ** (intArray.full a n values)
|--
  “ ((0 : Int) <= y) ” &&
  “ (1 <= 31) ” &&
  “ ((0 : Int) <= 1) ”

noncomputable def solver_safety_wit_18 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (bz : Int) (bx : Int) (y : Int) (by_count : Int) ,
forall (PreH1 : (y > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (x = 1)) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : ((0 : Int) <= bx)) (PreH21 : (bx <= 30)) (PreH22 : (BitScanState vx x bx)) (PreH23 : (1 <= y)) (PreH24 : (y <= vy)) (PreH25 : ((0 : Int) <= by_count)) (PreH26 : (by_count <= 30)) (PreH27 : (BitScanState vy y by_count)) (PreH28 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "z" ) )) # Int |-> (vz))
  ** ((( &( "bz" ) )) # Int |-> (bz))
  ** ((( &( "bx" ) )) # Int |-> (bx))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "by_count" ) )) # Int |-> (by_count))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (bz : Int) (bx : Int) (y : Int) (by_count : Int) ,
forall (PreH1 : (y > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (x = 1)) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : ((0 : Int) <= bx)) (PreH21 : (bx <= 30)) (PreH22 : (BitScanState vx x bx)) (PreH23 : (1 <= y)) (PreH24 : (y <= vy)) (PreH25 : ((0 : Int) <= by_count)) (PreH26 : (by_count <= 30)) (PreH27 : (BitScanState vy y by_count)) (PreH28 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "z" ) )) # Int |-> (vz))
  ** ((( &( "bz" ) )) # Int |-> (bz))
  ** ((( &( "bx" ) )) # Int |-> (bx))
  ** ((( &( "y" ) )) # Int |-> ((Z.shiftr y 1)))
  ** ((( &( "by_count" ) )) # Int |-> (by_count))
  ** (intArray.full a n values)
|--
  “ ((by_count + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (by_count + 1)) ”

noncomputable def solver_safety_wit_20 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (bz : Int) (bx : Int) (y : Int) (by_count : Int) ,
forall (PreH1 : (y > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (x = 1)) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : ((0 : Int) <= bx)) (PreH21 : (bx <= 30)) (PreH22 : (BitScanState vx x bx)) (PreH23 : (1 <= y)) (PreH24 : (y <= vy)) (PreH25 : ((0 : Int) <= by_count)) (PreH26 : (by_count <= 30)) (PreH27 : (BitScanState vy y by_count)) (PreH28 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "z" ) )) # Int |-> (vz))
  ** ((( &( "bz" ) )) # Int |-> (bz))
  ** ((( &( "bx" ) )) # Int |-> (bx))
  ** ((( &( "y" ) )) # Int |-> ((Z.shiftr y 1)))
  ** ((( &( "by_count" ) )) # Int |-> (by_count))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_21 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH6 : (1 <= i)) (PreH7 : ((i + 1) < n)) (PreH8 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH9 : (vy = (Znth i values (0 : Int)))) (PreH10 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH11 : (x = 1)) (PreH12 : (y = 1)) (PreH13 : (1 <= vx)) (PreH14 : (vx <= 1000000000)) (PreH15 : (1 <= vy)) (PreH16 : (vy <= 1000000000)) (PreH17 : (1 <= vz)) (PreH18 : (vz <= 1000000000)) (PreH19 : ((0 : Int) <= bx)) (PreH20 : (bx <= 30)) (PreH21 : (BitScanState vx x bx)) (PreH22 : ((0 : Int) <= by_count)) (PreH23 : (by_count <= 30)) (PreH24 : (BitScanState vy y by_count)) (PreH25 : (1 <= z)) (PreH26 : (z <= vz)) (PreH27 : ((0 : Int) <= bz)) (PreH28 : (bz <= 30)) (PreH29 : (BitScanState vz z bz)) (PreH30 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "bx" ) )) # Int |-> (bx))
  ** ((( &( "by_count" ) )) # Int |-> (by_count))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "bz" ) )) # Int |-> (bz))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (z > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (x = 1)) (PreH13 : (y = 1)) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : ((0 : Int) <= bx)) (PreH21 : (bx <= 30)) (PreH22 : (BitScanState vx x bx)) (PreH23 : ((0 : Int) <= by_count)) (PreH24 : (by_count <= 30)) (PreH25 : (BitScanState vy y by_count)) (PreH26 : (1 <= z)) (PreH27 : (z <= vz)) (PreH28 : ((0 : Int) <= bz)) (PreH29 : (bz <= 30)) (PreH30 : (BitScanState vz z bz)) (PreH31 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "bx" ) )) # Int |-> (bx))
  ** ((( &( "by_count" ) )) # Int |-> (by_count))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "bz" ) )) # Int |-> (bz))
  ** (intArray.full a n values)
|--
  “ ((0 : Int) <= z) ” &&
  “ (1 <= 31) ” &&
  “ ((0 : Int) <= 1) ”

noncomputable def solver_safety_wit_23 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (z > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (x = 1)) (PreH13 : (y = 1)) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : ((0 : Int) <= bx)) (PreH21 : (bx <= 30)) (PreH22 : (BitScanState vx x bx)) (PreH23 : ((0 : Int) <= by_count)) (PreH24 : (by_count <= 30)) (PreH25 : (BitScanState vy y by_count)) (PreH26 : (1 <= z)) (PreH27 : (z <= vz)) (PreH28 : ((0 : Int) <= bz)) (PreH29 : (bz <= 30)) (PreH30 : (BitScanState vz z bz)) (PreH31 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "bx" ) )) # Int |-> (bx))
  ** ((( &( "by_count" ) )) # Int |-> (by_count))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "bz" ) )) # Int |-> (bz))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (z > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (x = 1)) (PreH13 : (y = 1)) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : ((0 : Int) <= bx)) (PreH21 : (bx <= 30)) (PreH22 : (BitScanState vx x bx)) (PreH23 : ((0 : Int) <= by_count)) (PreH24 : (by_count <= 30)) (PreH25 : (BitScanState vy y by_count)) (PreH26 : (1 <= z)) (PreH27 : (z <= vz)) (PreH28 : ((0 : Int) <= bz)) (PreH29 : (bz <= 30)) (PreH30 : (BitScanState vz z bz)) (PreH31 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "bx" ) )) # Int |-> (bx))
  ** ((( &( "by_count" ) )) # Int |-> (by_count))
  ** ((( &( "z" ) )) # Int |-> ((Z.shiftr z 1)))
  ** ((( &( "bz" ) )) # Int |-> (bz))
  ** (intArray.full a n values)
|--
  “ ((bz + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (bz + 1)) ”

noncomputable def solver_safety_wit_25 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (z > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (x = 1)) (PreH13 : (y = 1)) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : ((0 : Int) <= bx)) (PreH21 : (bx <= 30)) (PreH22 : (BitScanState vx x bx)) (PreH23 : ((0 : Int) <= by_count)) (PreH24 : (by_count <= 30)) (PreH25 : (BitScanState vy y by_count)) (PreH26 : (1 <= z)) (PreH27 : (z <= vz)) (PreH28 : ((0 : Int) <= bz)) (PreH29 : (bz <= 30)) (PreH30 : (BitScanState vz z bz)) (PreH31 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "bx" ) )) # Int |-> (bx))
  ** ((( &( "by_count" ) )) # Int |-> (by_count))
  ** ((( &( "z" ) )) # Int |-> ((Z.shiftr z 1)))
  ** ((( &( "bz" ) )) # Int |-> (bz))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_26 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (by_count = bz)) (PreH2 : (bx = by_count)) (PreH3 : (z <= 1)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH9 : (1 <= i)) (PreH10 : ((i + 1) < n)) (PreH11 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH12 : (vy = (Znth i values (0 : Int)))) (PreH13 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH14 : (x = 1)) (PreH15 : (y = 1)) (PreH16 : (1 <= vx)) (PreH17 : (vx <= 1000000000)) (PreH18 : (1 <= vy)) (PreH19 : (vy <= 1000000000)) (PreH20 : (1 <= vz)) (PreH21 : (vz <= 1000000000)) (PreH22 : ((0 : Int) <= bx)) (PreH23 : (bx <= 30)) (PreH24 : (BitScanState vx x bx)) (PreH25 : ((0 : Int) <= by_count)) (PreH26 : (by_count <= 30)) (PreH27 : (BitScanState vy y by_count)) (PreH28 : (1 <= z)) (PreH29 : (z <= vz)) (PreH30 : ((0 : Int) <= bz)) (PreH31 : (bz <= 30)) (PreH32 : (BitScanState vz z bz)) (PreH33 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "bx" ) )) # Int |-> (bx))
  ** ((( &( "by_count" ) )) # Int |-> (by_count))
  ** ((( &( "z" ) )) # Int |-> (z))
  ** ((( &( "bz" ) )) # Int |-> (bz))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_27 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (bx ≠ by_count)) (PreH2 : (z <= 1)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : (1 <= i)) (PreH9 : ((i + 1) < n)) (PreH10 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH11 : (vy = (Znth i values (0 : Int)))) (PreH12 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH13 : (x = 1)) (PreH14 : (y = 1)) (PreH15 : (1 <= vx)) (PreH16 : (vx <= 1000000000)) (PreH17 : (1 <= vy)) (PreH18 : (vy <= 1000000000)) (PreH19 : (1 <= vz)) (PreH20 : (vz <= 1000000000)) (PreH21 : ((0 : Int) <= bx)) (PreH22 : (bx <= 30)) (PreH23 : (BitScanState vx x bx)) (PreH24 : ((0 : Int) <= by_count)) (PreH25 : (by_count <= 30)) (PreH26 : (BitScanState vy y by_count)) (PreH27 : (1 <= z)) (PreH28 : (z <= vz)) (PreH29 : ((0 : Int) <= bz)) (PreH30 : (bz <= 30)) (PreH31 : (BitScanState vz z bz)) (PreH32 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n values)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_28 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (bx ≠ by_count)) (PreH2 : (z <= 1)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : (1 <= i)) (PreH9 : ((i + 1) < n)) (PreH10 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH11 : (vy = (Znth i values (0 : Int)))) (PreH12 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH13 : (x = 1)) (PreH14 : (y = 1)) (PreH15 : (1 <= vx)) (PreH16 : (vx <= 1000000000)) (PreH17 : (1 <= vy)) (PreH18 : (vy <= 1000000000)) (PreH19 : (1 <= vz)) (PreH20 : (vz <= 1000000000)) (PreH21 : ((0 : Int) <= bx)) (PreH22 : (bx <= 30)) (PreH23 : (BitScanState vx x bx)) (PreH24 : ((0 : Int) <= by_count)) (PreH25 : (by_count <= 30)) (PreH26 : (BitScanState vy y by_count)) (PreH27 : (1 <= z)) (PreH28 : (z <= vz)) (PreH29 : ((0 : Int) <= bz)) (PreH30 : (bz <= 30)) (PreH31 : (BitScanState vz z bz)) (PreH32 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_29 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (by_count ≠ bz)) (PreH2 : (bx = by_count)) (PreH3 : (z <= 1)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH9 : (1 <= i)) (PreH10 : ((i + 1) < n)) (PreH11 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH12 : (vy = (Znth i values (0 : Int)))) (PreH13 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH14 : (x = 1)) (PreH15 : (y = 1)) (PreH16 : (1 <= vx)) (PreH17 : (vx <= 1000000000)) (PreH18 : (1 <= vy)) (PreH19 : (vy <= 1000000000)) (PreH20 : (1 <= vz)) (PreH21 : (vz <= 1000000000)) (PreH22 : ((0 : Int) <= bx)) (PreH23 : (bx <= 30)) (PreH24 : (BitScanState vx x bx)) (PreH25 : ((0 : Int) <= by_count)) (PreH26 : (by_count <= 30)) (PreH27 : (BitScanState vy y by_count)) (PreH28 : (1 <= z)) (PreH29 : (z <= vz)) (PreH30 : ((0 : Int) <= bz)) (PreH31 : (bz <= 30)) (PreH32 : (BitScanState vz z bz)) (PreH33 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n values)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_30 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (by_count ≠ bz)) (PreH2 : (bx = by_count)) (PreH3 : (z <= 1)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH9 : (1 <= i)) (PreH10 : ((i + 1) < n)) (PreH11 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH12 : (vy = (Znth i values (0 : Int)))) (PreH13 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH14 : (x = 1)) (PreH15 : (y = 1)) (PreH16 : (1 <= vx)) (PreH17 : (vx <= 1000000000)) (PreH18 : (1 <= vy)) (PreH19 : (vy <= 1000000000)) (PreH20 : (1 <= vz)) (PreH21 : (vz <= 1000000000)) (PreH22 : ((0 : Int) <= bx)) (PreH23 : (bx <= 30)) (PreH24 : (BitScanState vx x bx)) (PreH25 : ((0 : Int) <= by_count)) (PreH26 : (by_count <= 30)) (PreH27 : (BitScanState vy y by_count)) (PreH28 : (1 <= z)) (PreH29 : (z <= vz)) (PreH30 : ((0 : Int) <= bz)) (PreH31 : (bz <= 30)) (PreH32 : (BitScanState vz z bz)) (PreH33 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_31 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n values)
|--
  “ (60 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 60) ”

noncomputable def solver_safety_wit_32 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) ,
forall (PreH1 : (n > 60)) (PreH2 : ((i + 1) >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : (1 <= i)) (PreH9 : (i <= (n - 1))) (PreH10 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_33 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) ,
forall (PreH1 : (n <= 60)) (PreH2 : ((i + 1) >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : (1 <= i)) (PreH9 : (i <= (n - 1))) (PreH10 : (NoEqualBitTriplePrefix values i)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full ( &( "pre" ) ) 64 ((@repeat_Z Int) ((0 : Int)) (64)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_34 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (PrefixXorTable values prefixes i)) ,
  (intArray.full ( &( "pre" ) ) 64 ((@replace_Znth Int) ((i + 1)) ((Z.lxor (Znth i prefixes (0 : Int)) (Znth i values (0 : Int)))) (prefixes)))
  ** (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_35 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (PrefixXorTable values prefixes i)) ,
  (intArray.full ( &( "pre" ) ) 64 ((@replace_Znth Int) ((i + 1)) ((Z.lxor (Znth i prefixes (0 : Int)) (Znth i values (0 : Int)))) (prefixes)))
  ** (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_36 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (PrefixXorTable values prefixes i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_37 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (PrefixXorTable values prefixes i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_38 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (PrefixXorTable values prefixes i)) ,
  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  “ (INT_MAX <= INT_MAX) ” &&
  “ ((INT_MIN) <= INT_MAX) ”

noncomputable def solver_safety_wit_39 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (PrefixXorTable values prefixes i)) ,
  ((( &( "l" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |-> (INT_MAX))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_40 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (ans : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 60)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH6 : ((0 : Int) <= l)) (PreH7 : (l < n)) (PreH8 : (l <= mid)) (PreH9 : (mid <= (n - 1))) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= INT_MAX)) (PreH12 : (PrefixXorTable values prefixes n)) (PreH13 : (BruteSearchState values l mid (mid + 1) ans)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  “ ((mid + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (mid + 1)) ”

noncomputable def solver_safety_wit_41 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (ans : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (values)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 60)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH6 : ((0 : Int) <= l)) (PreH7 : (l < n)) (PreH8 : (l <= mid)) (PreH9 : (mid <= (n - 1))) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= INT_MAX)) (PreH12 : (PrefixXorTable values prefixes n)) (PreH13 : (BruteSearchState values l mid (mid + 1) ans)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_42 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (ans : Int) ,
forall (PreH1 : ((mid + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l < n)) (PreH9 : (l <= mid)) (PreH10 : (mid <= (n - 1))) (PreH11 : ((0 : Int) <= ans)) (PreH12 : (ans <= INT_MAX)) (PreH13 : (PrefixXorTable values prefixes n)) (PreH14 : (BruteSearchState values l mid (mid + 1) ans)) ,
  ((( &( "r" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  “ ((mid + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (mid + 1)) ”

noncomputable def solver_safety_wit_43 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (ans : Int) ,
forall (PreH1 : ((mid + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l < n)) (PreH9 : (l <= mid)) (PreH10 : (mid <= (n - 1))) (PreH11 : ((0 : Int) <= ans)) (PreH12 : (ans <= INT_MAX)) (PreH13 : (PrefixXorTable values prefixes n)) (PreH14 : (BruteSearchState values l mid (mid + 1) ans)) ,
  ((( &( "r" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_44 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (r < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= mid)) (PreH9 : ((mid + 1) < n)) (PreH10 : ((mid + 1) <= r)) (PreH11 : (r <= n)) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans <= INT_MAX)) (PreH14 : (PrefixXorTable values prefixes n)) (PreH15 : (BruteSearchState values l mid r ans)) ,
  (intArray.full ( &( "pre" ) ) 64 prefixes)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
|--
  “ ((mid + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (mid + 1)) ”

noncomputable def solver_safety_wit_45 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (r < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= mid)) (PreH9 : ((mid + 1) < n)) (PreH10 : ((mid + 1) <= r)) (PreH11 : (r <= n)) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans <= INT_MAX)) (PreH14 : (PrefixXorTable values prefixes n)) (PreH15 : (BruteSearchState values l mid r ans)) ,
  (intArray.full ( &( "pre" ) ) 64 prefixes)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
|--
  “ ((r + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r + 1)) ”

noncomputable def solver_safety_wit_46 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (r < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= mid)) (PreH9 : ((mid + 1) < n)) (PreH10 : ((mid + 1) <= r)) (PreH11 : (r <= n)) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans <= INT_MAX)) (PreH14 : (PrefixXorTable values prefixes n)) (PreH15 : (BruteSearchState values l mid r ans)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  “ ((mid + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (mid + 1)) ”

noncomputable def solver_safety_wit_47 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (r < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= mid)) (PreH9 : ((mid + 1) < n)) (PreH10 : ((mid + 1) <= r)) (PreH11 : (r <= n)) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans <= INT_MAX)) (PreH14 : (PrefixXorTable values prefixes n)) (PreH15 : (BruteSearchState values l mid r ans)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_48 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (r < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= mid)) (PreH9 : ((mid + 1) < n)) (PreH10 : ((mid + 1) <= r)) (PreH11 : (r <= n)) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans <= INT_MAX)) (PreH14 : (PrefixXorTable values prefixes n)) (PreH15 : (BruteSearchState values l mid r ans)) ,
  (intArray.full ( &( "pre" ) ) 64 prefixes)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_49 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (r < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= mid)) (PreH9 : ((mid + 1) < n)) (PreH10 : ((mid + 1) <= r)) (PreH11 : (r <= n)) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans <= INT_MAX)) (PreH14 : (PrefixXorTable values prefixes n)) (PreH15 : (BruteSearchState values l mid r ans)) ,
  (intArray.full ( &( "pre" ) ) 64 prefixes)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_50 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : ((Z.lxor (Znth (mid + 1) prefixes (0 : Int)) (Znth l prefixes (0 : Int))) > (Z.lxor (Znth (r + 1) prefixes (0 : Int)) (Znth (mid + 1) prefixes (0 : Int))))) (PreH2 : (r < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 60)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : ((0 : Int) <= l)) (PreH9 : (l <= mid)) (PreH10 : ((mid + 1) < n)) (PreH11 : ((mid + 1) <= r)) (PreH12 : (r <= n)) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= INT_MAX)) (PreH15 : (PrefixXorTable values prefixes n)) (PreH16 : (BruteSearchState values l mid r ans)) ,
  (intArray.full ( &( "pre" ) ) 64 prefixes)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
|--
  “ (((r - l) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((r - l) - 1)) ”

noncomputable def solver_safety_wit_51 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : ((Z.lxor (Znth (mid + 1) prefixes (0 : Int)) (Znth l prefixes (0 : Int))) > (Z.lxor (Znth (r + 1) prefixes (0 : Int)) (Znth (mid + 1) prefixes (0 : Int))))) (PreH2 : (r < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 60)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : ((0 : Int) <= l)) (PreH9 : (l <= mid)) (PreH10 : ((mid + 1) < n)) (PreH11 : ((mid + 1) <= r)) (PreH12 : (r <= n)) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= INT_MAX)) (PreH15 : (PrefixXorTable values prefixes n)) (PreH16 : (BruteSearchState values l mid r ans)) ,
  (intArray.full ( &( "pre" ) ) 64 prefixes)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
|--
  “ ((r - l) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r - l)) ”

noncomputable def solver_safety_wit_52 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : ((Z.lxor (Znth (mid + 1) prefixes (0 : Int)) (Znth l prefixes (0 : Int))) > (Z.lxor (Znth (r + 1) prefixes (0 : Int)) (Znth (mid + 1) prefixes (0 : Int))))) (PreH2 : (r < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 60)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : ((0 : Int) <= l)) (PreH9 : (l <= mid)) (PreH10 : ((mid + 1) < n)) (PreH11 : ((mid + 1) <= r)) (PreH12 : (r <= n)) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= INT_MAX)) (PreH15 : (PrefixXorTable values prefixes n)) (PreH16 : (BruteSearchState values l mid r ans)) ,
  (intArray.full ( &( "pre" ) ) 64 prefixes)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_53 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (((r - l) - 1) < ans)) (PreH2 : ((Z.lxor (Znth (mid + 1) prefixes (0 : Int)) (Znth l prefixes (0 : Int))) > (Z.lxor (Znth (r + 1) prefixes (0 : Int)) (Znth (mid + 1) prefixes (0 : Int))))) (PreH3 : (r < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 60)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l <= mid)) (PreH11 : ((mid + 1) < n)) (PreH12 : ((mid + 1) <= r)) (PreH13 : (r <= n)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= INT_MAX)) (PreH16 : (PrefixXorTable values prefixes n)) (PreH17 : (BruteSearchState values l mid r ans)) ,
  (intArray.full ( &( "pre" ) ) 64 prefixes)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
|--
  “ (((r - l) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((r - l) - 1)) ”

noncomputable def solver_safety_wit_54 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (((r - l) - 1) < ans)) (PreH2 : ((Z.lxor (Znth (mid + 1) prefixes (0 : Int)) (Znth l prefixes (0 : Int))) > (Z.lxor (Znth (r + 1) prefixes (0 : Int)) (Znth (mid + 1) prefixes (0 : Int))))) (PreH3 : (r < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 60)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l <= mid)) (PreH11 : ((mid + 1) < n)) (PreH12 : ((mid + 1) <= r)) (PreH13 : (r <= n)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= INT_MAX)) (PreH16 : (PrefixXorTable values prefixes n)) (PreH17 : (BruteSearchState values l mid r ans)) ,
  (intArray.full ( &( "pre" ) ) 64 prefixes)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
|--
  “ ((r - l) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r - l)) ”

noncomputable def solver_safety_wit_55 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (((r - l) - 1) < ans)) (PreH2 : ((Z.lxor (Znth (mid + 1) prefixes (0 : Int)) (Znth l prefixes (0 : Int))) > (Z.lxor (Znth (r + 1) prefixes (0 : Int)) (Znth (mid + 1) prefixes (0 : Int))))) (PreH3 : (r < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 60)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l <= mid)) (PreH11 : ((mid + 1) < n)) (PreH12 : ((mid + 1) <= r)) (PreH13 : (r <= n)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= INT_MAX)) (PreH16 : (PrefixXorTable values prefixes n)) (PreH17 : (BruteSearchState values l mid r ans)) ,
  (intArray.full ( &( "pre" ) ) 64 prefixes)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_56 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (ans : Int) ,
forall (PreH1 : (ans = INT_MAX)) (PreH2 : (l >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 60)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : ((0 : Int) <= l)) (PreH9 : (l <= n)) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= INT_MAX)) (PreH12 : (PrefixXorTable values prefixes n)) (PreH13 : (BruteSearchState values l l (l + 1) ans)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_57 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (ans : Int) ,
forall (PreH1 : (l >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= n)) (PreH9 : ((0 : Int) <= ans)) (PreH10 : (ans <= INT_MAX)) (PreH11 : (PrefixXorTable values prefixes n)) (PreH12 : (BruteSearchState values l l (l + 1) ans)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  “ (INT_MAX <= INT_MAX) ” &&
  “ ((INT_MIN) <= INT_MAX) ”

noncomputable def solver_safety_wit_58 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (ans : Int) ,
forall (PreH1 : (ans = INT_MAX)) (PreH2 : (l >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 60)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : ((0 : Int) <= l)) (PreH9 : (l <= n)) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= INT_MAX)) (PreH12 : (PrefixXorTable values prefixes n)) (PreH13 : (BruteSearchState values l l (l + 1) ans)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_59 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (ans : Int) ,
forall (PreH1 : ((mid + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l < n)) (PreH9 : (l <= mid)) (PreH10 : (mid <= (n - 1))) (PreH11 : ((0 : Int) <= ans)) (PreH12 : (ans <= INT_MAX)) (PreH13 : (PrefixXorTable values prefixes n)) (PreH14 : (BruteSearchState values l mid (mid + 1) ans)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  “ ((l + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (l + 1)) ”

noncomputable def solver_safety_wit_60 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (ans : Int) ,
forall (PreH1 : ((mid + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l < n)) (PreH9 : (l <= mid)) (PreH10 : (mid <= (n - 1))) (PreH11 : ((0 : Int) <= ans)) (PreH12 : (ans <= INT_MAX)) (PreH13 : (PrefixXorTable values prefixes n)) (PreH14 : (BruteSearchState values l mid (mid + 1) ans)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_61 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (r >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= mid)) (PreH9 : ((mid + 1) < n)) (PreH10 : ((mid + 1) <= r)) (PreH11 : (r <= n)) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans <= INT_MAX)) (PreH14 : (PrefixXorTable values prefixes n)) (PreH15 : (BruteSearchState values l mid r ans)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  “ ((mid + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (mid + 1)) ”

noncomputable def solver_safety_wit_62 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (r >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= mid)) (PreH9 : ((mid + 1) < n)) (PreH10 : ((mid + 1) <= r)) (PreH11 : (r <= n)) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans <= INT_MAX)) (PreH14 : (PrefixXorTable values prefixes n)) (PreH15 : (BruteSearchState values l mid r ans)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_63 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (((r - l) - 1) < ans)) (PreH2 : ((Z.lxor (Znth (mid + 1) prefixes (0 : Int)) (Znth l prefixes (0 : Int))) > (Z.lxor (Znth (r + 1) prefixes (0 : Int)) (Znth (mid + 1) prefixes (0 : Int))))) (PreH3 : (r < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 60)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l <= mid)) (PreH11 : ((mid + 1) < n)) (PreH12 : ((mid + 1) <= r)) (PreH13 : (r <= n)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= INT_MAX)) (PreH16 : (PrefixXorTable values prefixes n)) (PreH17 : (BruteSearchState values l mid r ans)) ,
  (intArray.full ( &( "pre" ) ) 64 prefixes)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ans" ) )) # Int |-> (((r - l) - 1)))
  ** (intArray.full a n values)
|--
  “ ((r + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r + 1)) ”

noncomputable def solver_safety_wit_64 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (((r - l) - 1) < ans)) (PreH2 : ((Z.lxor (Znth (mid + 1) prefixes (0 : Int)) (Znth l prefixes (0 : Int))) > (Z.lxor (Znth (r + 1) prefixes (0 : Int)) (Znth (mid + 1) prefixes (0 : Int))))) (PreH3 : (r < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 60)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l <= mid)) (PreH11 : ((mid + 1) < n)) (PreH12 : ((mid + 1) <= r)) (PreH13 : (r <= n)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= INT_MAX)) (PreH16 : (PrefixXorTable values prefixes n)) (PreH17 : (BruteSearchState values l mid r ans)) ,
  (intArray.full ( &( "pre" ) ) 64 prefixes)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ans" ) )) # Int |-> (((r - l) - 1)))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_65 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : ((Z.lxor (Znth (mid + 1) prefixes (0 : Int)) (Znth l prefixes (0 : Int))) <= (Z.lxor (Znth (r + 1) prefixes (0 : Int)) (Znth (mid + 1) prefixes (0 : Int))))) (PreH2 : (r < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 60)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : ((0 : Int) <= l)) (PreH9 : (l <= mid)) (PreH10 : ((mid + 1) < n)) (PreH11 : ((mid + 1) <= r)) (PreH12 : (r <= n)) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= INT_MAX)) (PreH15 : (PrefixXorTable values prefixes n)) (PreH16 : (BruteSearchState values l mid r ans)) ,
  (intArray.full ( &( "pre" ) ) 64 prefixes)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
|--
  “ ((r + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r + 1)) ”

noncomputable def solver_safety_wit_66 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : ((Z.lxor (Znth (mid + 1) prefixes (0 : Int)) (Znth l prefixes (0 : Int))) <= (Z.lxor (Znth (r + 1) prefixes (0 : Int)) (Znth (mid + 1) prefixes (0 : Int))))) (PreH2 : (r < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 60)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : ((0 : Int) <= l)) (PreH9 : (l <= mid)) (PreH10 : ((mid + 1) < n)) (PreH11 : ((mid + 1) <= r)) (PreH12 : (r <= n)) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= INT_MAX)) (PreH15 : (PrefixXorTable values prefixes n)) (PreH16 : (BruteSearchState values l mid r ans)) ,
  (intArray.full ( &( "pre" ) ) 64 prefixes)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_67 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (((r - l) - 1) >= ans)) (PreH2 : ((Z.lxor (Znth (mid + 1) prefixes (0 : Int)) (Znth l prefixes (0 : Int))) > (Z.lxor (Znth (r + 1) prefixes (0 : Int)) (Znth (mid + 1) prefixes (0 : Int))))) (PreH3 : (r < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 60)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l <= mid)) (PreH11 : ((mid + 1) < n)) (PreH12 : ((mid + 1) <= r)) (PreH13 : (r <= n)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= INT_MAX)) (PreH16 : (PrefixXorTable values prefixes n)) (PreH17 : (BruteSearchState values l mid r ans)) ,
  (intArray.full ( &( "pre" ) ) 64 prefixes)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
|--
  “ ((r + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r + 1)) ”

noncomputable def solver_safety_wit_68 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (((r - l) - 1) >= ans)) (PreH2 : ((Z.lxor (Znth (mid + 1) prefixes (0 : Int)) (Znth l prefixes (0 : Int))) > (Z.lxor (Znth (r + 1) prefixes (0 : Int)) (Znth (mid + 1) prefixes (0 : Int))))) (PreH3 : (r < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 60)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l <= mid)) (PreH11 : ((mid + 1) < n)) (PreH12 : ((mid + 1) <= r)) (PreH13 : (r <= n)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= INT_MAX)) (PreH16 : (PrefixXorTable values prefixes n)) (PreH17 : (BruteSearchState values l mid r ans)) ,
  (intArray.full ( &( "pre" ) ) 64 prefixes)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (2 <= ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (values)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ ((i + 1) < ((@Zlength Int) (values)))) -> ((Znth i values (0 : Int)) <= (Znth (i + 1) values (0 : Int))))) (PreH5 : (n = ((@Zlength Int) (values)))) ,
  (intArray.full a n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n - 1)) ” &&
  “ (NoEqualBitTriplePrefix values 1) ”
  &&  (intArray.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) ,
forall (PreH1 : (2 <= ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (values)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ ((i + 1) < ((@Zlength Int) (values)))) -> ((Znth i values (0 : Int)) <= (Znth (i + 1) values (0 : Int))))) (PreH5 : (n = ((@Zlength Int) (values)))) ,
  TT && emp 
|--
  “ (NoEqualBitTriplePrefix values 1) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) ,
forall (PreH1 : (2 <= ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (values)) <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ ((i + 1) < ((@Zlength Int) (values)))) -> ((Znth i values (0 : Int)) <= (Znth (i + 1) values (0 : Int))))) (PreH5 : (n = ((@Zlength Int) (values)))) ,
  (NoEqualBitTriplePrefix values 1)

noncomputable def solver_entail_wit_2 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : (NoEqualBitTriplePrefix values i)) ,
  (intArray.full a n values)
|--
  EX vx : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ (1 <= i) ” &&
  “ ((i + 1) < n) ” &&
  “ (vx = (Znth (i - 1) values (0 : Int))) ” &&
  “ ((Znth i values (0 : Int)) = (Znth i values (0 : Int))) ” &&
  “ ((Znth (i + 1) values (0 : Int)) = (Znth (i + 1) values (0 : Int))) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (1 <= vx) ” &&
  “ (vx <= 1000000000) ” &&
  “ (1 <= (Znth i values (0 : Int))) ” &&
  “ ((Znth i values (0 : Int)) <= 1000000000) ” &&
  “ (1 <= (Znth (i + 1) values (0 : Int))) ” &&
  “ ((Znth (i + 1) values (0 : Int)) <= 1000000000) ” &&
  “ (1 <= (Znth (i - 1) values (0 : Int))) ” &&
  “ ((Znth (i - 1) values (0 : Int)) <= vx) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 30) ” &&
  “ (BitScanState vx (Znth (i - 1) values (0 : Int)) (0 : Int)) ” &&
  “ (NoEqualBitTriplePrefix values i) ”
  &&  (intArray.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : (NoEqualBitTriplePrefix values i)) ,
  TT && emp 
|--
  “ (BitScanState (Znth (i - 1) values (0 : Int)) (Znth (i - 1) values (0 : Int)) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : (NoEqualBitTriplePrefix values i)) ,
  (BitScanState (Znth (i - 1) values (0 : Int)) (Znth (i - 1) values (0 : Int)) (0 : Int))

noncomputable def solver_entail_wit_3 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (by_count : Int) (bz : Int) (x : Int) (bx : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (by_count = (0 : Int))) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : (1 <= x)) (PreH21 : (x <= vx)) (PreH22 : ((0 : Int) <= bx)) (PreH23 : (bx <= 30)) (PreH24 : (BitScanState vx x bx)) (PreH25 : (NoEqualBitTriplePrefix values i)) ,
  (intArray.full a n values)
|--
  EX vx_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ (1 <= i) ” &&
  “ ((i + 1) < n) ” &&
  “ (vx_2 = (Znth (i - 1) values (0 : Int))) ” &&
  “ (vy = (Znth i values (0 : Int))) ” &&
  “ (vz = (Znth (i + 1) values (0 : Int))) ” &&
  “ (by_count = (0 : Int)) ” &&
  “ (bz = (0 : Int)) ” &&
  “ (1 <= vx_2) ” &&
  “ (vx_2 <= 1000000000) ” &&
  “ (1 <= vy) ” &&
  “ (vy <= 1000000000) ” &&
  “ (1 <= vz) ” &&
  “ (vz <= 1000000000) ” &&
  “ (1 <= (Z.shiftr x 1)) ” &&
  “ ((Z.shiftr x 1) <= vx_2) ” &&
  “ ((0 : Int) <= (bx + 1)) ” &&
  “ ((bx + 1) <= 30) ” &&
  “ (BitScanState vx_2 (Z.shiftr x 1) (bx + 1)) ” &&
  “ (NoEqualBitTriplePrefix values i) ”
  &&  (intArray.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (by_count : Int) (bz : Int) (x : Int) (bx : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (by_count = (0 : Int))) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : (1 <= x)) (PreH21 : (x <= vx)) (PreH22 : ((0 : Int) <= bx)) (PreH23 : (bx <= 30)) (PreH24 : (BitScanState vx x bx)) (PreH25 : (NoEqualBitTriplePrefix values i)) ,
  TT && emp 
|--
  “ (BitScanState vx (Z.shiftr x 1) (bx + 1)) ” &&
  “ ((bx + 1) <= 30) ” &&
  “ ((Z.shiftr x 1) <= vx) ” &&
  “ (1 <= (Z.shiftr x 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (by_count : Int) (bz : Int) (x : Int) (bx : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (by_count = (0 : Int))) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : (1 <= x)) (PreH21 : (x <= vx)) (PreH22 : ((0 : Int) <= bx)) (PreH23 : (bx <= 30)) (PreH24 : (BitScanState vx x bx)) (PreH25 : (NoEqualBitTriplePrefix values i)) ,
  (BitScanState vx (Z.shiftr x 1) (bx + 1))

noncomputable def solver_entail_wit_3_split_goal_2 : Prop :=
  forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (by_count : Int) (bz : Int) (x : Int) (bx : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (by_count = (0 : Int))) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : (1 <= x)) (PreH21 : (x <= vx)) (PreH22 : ((0 : Int) <= bx)) (PreH23 : (bx <= 30)) (PreH24 : (BitScanState vx x bx)) (PreH25 : (NoEqualBitTriplePrefix values i)) ,
  ((bx + 1) <= 30)

noncomputable def solver_entail_wit_3_split_goal_3 : Prop :=
  forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (by_count : Int) (bz : Int) (x : Int) (bx : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (by_count = (0 : Int))) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : (1 <= x)) (PreH21 : (x <= vx)) (PreH22 : ((0 : Int) <= bx)) (PreH23 : (bx <= 30)) (PreH24 : (BitScanState vx x bx)) (PreH25 : (NoEqualBitTriplePrefix values i)) ,
  ((Z.shiftr x 1) <= vx)

noncomputable def solver_entail_wit_3_split_goal_4 : Prop :=
  forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (by_count : Int) (bz : Int) (x : Int) (bx : Int) ,
forall (PreH1 : (x > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (by_count = (0 : Int))) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : (1 <= x)) (PreH21 : (x <= vx)) (PreH22 : ((0 : Int) <= bx)) (PreH23 : (bx <= 30)) (PreH24 : (BitScanState vx x bx)) (PreH25 : (NoEqualBitTriplePrefix values i)) ,
  (1 <= (Z.shiftr x 1))

noncomputable def solver_entail_wit_4 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (by_count : Int) (bz : Int) (x : Int) (bx : Int) ,
forall (PreH1 : (x <= 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (by_count = (0 : Int))) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : (1 <= x)) (PreH21 : (x <= vx)) (PreH22 : ((0 : Int) <= bx)) (PreH23 : (bx <= 30)) (PreH24 : (BitScanState vx x bx)) (PreH25 : (NoEqualBitTriplePrefix values i)) ,
  (intArray.full a n values)
|--
  EX vx_2 : Int, EX vy_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ (1 <= i) ” &&
  “ ((i + 1) < n) ” &&
  “ (vx_2 = (Znth (i - 1) values (0 : Int))) ” &&
  “ (vy_2 = (Znth i values (0 : Int))) ” &&
  “ (vz = (Znth (i + 1) values (0 : Int))) ” &&
  “ (x = 1) ” &&
  “ (bz = (0 : Int)) ” &&
  “ (1 <= vx_2) ” &&
  “ (vx_2 <= 1000000000) ” &&
  “ (1 <= vy_2) ” &&
  “ (vy_2 <= 1000000000) ” &&
  “ (1 <= vz) ” &&
  “ (vz <= 1000000000) ” &&
  “ ((0 : Int) <= bx) ” &&
  “ (bx <= 30) ” &&
  “ (BitScanState vx_2 x bx) ” &&
  “ (1 <= vy) ” &&
  “ (vy <= vy_2) ” &&
  “ ((0 : Int) <= by_count) ” &&
  “ (by_count <= 30) ” &&
  “ (BitScanState vy_2 vy by_count) ” &&
  “ (NoEqualBitTriplePrefix values i) ”
  &&  (intArray.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (by_count : Int) (bz : Int) (x : Int) (bx : Int) ,
forall (PreH1 : (x <= 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (by_count = (0 : Int))) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : (1 <= x)) (PreH21 : (x <= vx)) (PreH22 : ((0 : Int) <= bx)) (PreH23 : (bx <= 30)) (PreH24 : (BitScanState vx x bx)) (PreH25 : (NoEqualBitTriplePrefix values i)) ,
  TT && emp 
|--
  “ (BitScanState vy vy (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (by_count : Int) (bz : Int) (x : Int) (bx : Int) ,
forall (PreH1 : (x <= 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (by_count = (0 : Int))) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : (1 <= x)) (PreH21 : (x <= vx)) (PreH22 : ((0 : Int) <= bx)) (PreH23 : (bx <= 30)) (PreH24 : (BitScanState vx x bx)) (PreH25 : (NoEqualBitTriplePrefix values i)) ,
  (BitScanState vy vy (0 : Int))

noncomputable def solver_entail_wit_5 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (bz : Int) (bx : Int) (y : Int) (by_count : Int) ,
forall (PreH1 : (y > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (x = 1)) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : ((0 : Int) <= bx)) (PreH21 : (bx <= 30)) (PreH22 : (BitScanState vx x bx)) (PreH23 : (1 <= y)) (PreH24 : (y <= vy)) (PreH25 : ((0 : Int) <= by_count)) (PreH26 : (by_count <= 30)) (PreH27 : (BitScanState vy y by_count)) (PreH28 : (NoEqualBitTriplePrefix values i)) ,
  (intArray.full a n values)
|--
  EX vx_2 : Int, EX vy_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ (1 <= i) ” &&
  “ ((i + 1) < n) ” &&
  “ (vx_2 = (Znth (i - 1) values (0 : Int))) ” &&
  “ (vy_2 = (Znth i values (0 : Int))) ” &&
  “ (vz = (Znth (i + 1) values (0 : Int))) ” &&
  “ (x = 1) ” &&
  “ (bz = (0 : Int)) ” &&
  “ (1 <= vx_2) ” &&
  “ (vx_2 <= 1000000000) ” &&
  “ (1 <= vy_2) ” &&
  “ (vy_2 <= 1000000000) ” &&
  “ (1 <= vz) ” &&
  “ (vz <= 1000000000) ” &&
  “ ((0 : Int) <= bx) ” &&
  “ (bx <= 30) ” &&
  “ (BitScanState vx_2 x bx) ” &&
  “ (1 <= (Z.shiftr y 1)) ” &&
  “ ((Z.shiftr y 1) <= vy_2) ” &&
  “ ((0 : Int) <= (by_count + 1)) ” &&
  “ ((by_count + 1) <= 30) ” &&
  “ (BitScanState vy_2 (Z.shiftr y 1) (by_count + 1)) ” &&
  “ (NoEqualBitTriplePrefix values i) ”
  &&  (intArray.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (bz : Int) (bx : Int) (y : Int) (by_count : Int) ,
forall (PreH1 : (y > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (x = 1)) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : ((0 : Int) <= bx)) (PreH21 : (bx <= 30)) (PreH22 : (BitScanState vx x bx)) (PreH23 : (1 <= y)) (PreH24 : (y <= vy)) (PreH25 : ((0 : Int) <= by_count)) (PreH26 : (by_count <= 30)) (PreH27 : (BitScanState vy y by_count)) (PreH28 : (NoEqualBitTriplePrefix values i)) ,
  TT && emp 
|--
  “ (BitScanState vy (Z.shiftr y 1) (by_count + 1)) ” &&
  “ ((by_count + 1) <= 30) ” &&
  “ ((Z.shiftr y 1) <= vy) ” &&
  “ (1 <= (Z.shiftr y 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (bz : Int) (bx : Int) (y : Int) (by_count : Int) ,
forall (PreH1 : (y > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (x = 1)) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : ((0 : Int) <= bx)) (PreH21 : (bx <= 30)) (PreH22 : (BitScanState vx x bx)) (PreH23 : (1 <= y)) (PreH24 : (y <= vy)) (PreH25 : ((0 : Int) <= by_count)) (PreH26 : (by_count <= 30)) (PreH27 : (BitScanState vy y by_count)) (PreH28 : (NoEqualBitTriplePrefix values i)) ,
  (BitScanState vy (Z.shiftr y 1) (by_count + 1))

noncomputable def solver_entail_wit_5_split_goal_2 : Prop :=
  forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (bz : Int) (bx : Int) (y : Int) (by_count : Int) ,
forall (PreH1 : (y > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (x = 1)) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : ((0 : Int) <= bx)) (PreH21 : (bx <= 30)) (PreH22 : (BitScanState vx x bx)) (PreH23 : (1 <= y)) (PreH24 : (y <= vy)) (PreH25 : ((0 : Int) <= by_count)) (PreH26 : (by_count <= 30)) (PreH27 : (BitScanState vy y by_count)) (PreH28 : (NoEqualBitTriplePrefix values i)) ,
  ((by_count + 1) <= 30)

noncomputable def solver_entail_wit_5_split_goal_3 : Prop :=
  forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (bz : Int) (bx : Int) (y : Int) (by_count : Int) ,
forall (PreH1 : (y > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (x = 1)) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : ((0 : Int) <= bx)) (PreH21 : (bx <= 30)) (PreH22 : (BitScanState vx x bx)) (PreH23 : (1 <= y)) (PreH24 : (y <= vy)) (PreH25 : ((0 : Int) <= by_count)) (PreH26 : (by_count <= 30)) (PreH27 : (BitScanState vy y by_count)) (PreH28 : (NoEqualBitTriplePrefix values i)) ,
  ((Z.shiftr y 1) <= vy)

noncomputable def solver_entail_wit_5_split_goal_4 : Prop :=
  forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (bz : Int) (bx : Int) (y : Int) (by_count : Int) ,
forall (PreH1 : (y > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (x = 1)) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : ((0 : Int) <= bx)) (PreH21 : (bx <= 30)) (PreH22 : (BitScanState vx x bx)) (PreH23 : (1 <= y)) (PreH24 : (y <= vy)) (PreH25 : ((0 : Int) <= by_count)) (PreH26 : (by_count <= 30)) (PreH27 : (BitScanState vy y by_count)) (PreH28 : (NoEqualBitTriplePrefix values i)) ,
  (1 <= (Z.shiftr y 1))

noncomputable def solver_entail_wit_6 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (bz : Int) (bx : Int) (y : Int) (by_count : Int) ,
forall (PreH1 : (y <= 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (x = 1)) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : ((0 : Int) <= bx)) (PreH21 : (bx <= 30)) (PreH22 : (BitScanState vx x bx)) (PreH23 : (1 <= y)) (PreH24 : (y <= vy)) (PreH25 : ((0 : Int) <= by_count)) (PreH26 : (by_count <= 30)) (PreH27 : (BitScanState vy y by_count)) (PreH28 : (NoEqualBitTriplePrefix values i)) ,
  (intArray.full a n values)
|--
  EX vx_2 : Int, EX vy_2 : Int, EX vz_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ (1 <= i) ” &&
  “ ((i + 1) < n) ” &&
  “ (vx_2 = (Znth (i - 1) values (0 : Int))) ” &&
  “ (vy_2 = (Znth i values (0 : Int))) ” &&
  “ (vz_2 = (Znth (i + 1) values (0 : Int))) ” &&
  “ (x = 1) ” &&
  “ (y = 1) ” &&
  “ (1 <= vx_2) ” &&
  “ (vx_2 <= 1000000000) ” &&
  “ (1 <= vy_2) ” &&
  “ (vy_2 <= 1000000000) ” &&
  “ (1 <= vz_2) ” &&
  “ (vz_2 <= 1000000000) ” &&
  “ ((0 : Int) <= bx) ” &&
  “ (bx <= 30) ” &&
  “ (BitScanState vx_2 x bx) ” &&
  “ ((0 : Int) <= by_count) ” &&
  “ (by_count <= 30) ” &&
  “ (BitScanState vy_2 y by_count) ” &&
  “ (1 <= vz) ” &&
  “ (vz <= vz_2) ” &&
  “ ((0 : Int) <= bz) ” &&
  “ (bz <= 30) ” &&
  “ (BitScanState vz_2 vz bz) ” &&
  “ (NoEqualBitTriplePrefix values i) ”
  &&  (intArray.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (bz : Int) (bx : Int) (y : Int) (by_count : Int) ,
forall (PreH1 : (y <= 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (x = 1)) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : ((0 : Int) <= bx)) (PreH21 : (bx <= 30)) (PreH22 : (BitScanState vx x bx)) (PreH23 : (1 <= y)) (PreH24 : (y <= vy)) (PreH25 : ((0 : Int) <= by_count)) (PreH26 : (by_count <= 30)) (PreH27 : (BitScanState vy y by_count)) (PreH28 : (NoEqualBitTriplePrefix values i)) ,
  TT && emp 
|--
  “ (BitScanState vz vz (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (bz : Int) (bx : Int) (y : Int) (by_count : Int) ,
forall (PreH1 : (y <= 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (x = 1)) (PreH13 : (bz = (0 : Int))) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : ((0 : Int) <= bx)) (PreH21 : (bx <= 30)) (PreH22 : (BitScanState vx x bx)) (PreH23 : (1 <= y)) (PreH24 : (y <= vy)) (PreH25 : ((0 : Int) <= by_count)) (PreH26 : (by_count <= 30)) (PreH27 : (BitScanState vy y by_count)) (PreH28 : (NoEqualBitTriplePrefix values i)) ,
  (BitScanState vz vz (0 : Int))

noncomputable def solver_entail_wit_7 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (z > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (x = 1)) (PreH13 : (y = 1)) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : ((0 : Int) <= bx)) (PreH21 : (bx <= 30)) (PreH22 : (BitScanState vx x bx)) (PreH23 : ((0 : Int) <= by_count)) (PreH24 : (by_count <= 30)) (PreH25 : (BitScanState vy y by_count)) (PreH26 : (1 <= z)) (PreH27 : (z <= vz)) (PreH28 : ((0 : Int) <= bz)) (PreH29 : (bz <= 30)) (PreH30 : (BitScanState vz z bz)) (PreH31 : (NoEqualBitTriplePrefix values i)) ,
  (intArray.full a n values)
|--
  EX vx_2 : Int, EX vy_2 : Int, EX vz_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ (1 <= i) ” &&
  “ ((i + 1) < n) ” &&
  “ (vx_2 = (Znth (i - 1) values (0 : Int))) ” &&
  “ (vy_2 = (Znth i values (0 : Int))) ” &&
  “ (vz_2 = (Znth (i + 1) values (0 : Int))) ” &&
  “ (x = 1) ” &&
  “ (y = 1) ” &&
  “ (1 <= vx_2) ” &&
  “ (vx_2 <= 1000000000) ” &&
  “ (1 <= vy_2) ” &&
  “ (vy_2 <= 1000000000) ” &&
  “ (1 <= vz_2) ” &&
  “ (vz_2 <= 1000000000) ” &&
  “ ((0 : Int) <= bx) ” &&
  “ (bx <= 30) ” &&
  “ (BitScanState vx_2 x bx) ” &&
  “ ((0 : Int) <= by_count) ” &&
  “ (by_count <= 30) ” &&
  “ (BitScanState vy_2 y by_count) ” &&
  “ (1 <= (Z.shiftr z 1)) ” &&
  “ ((Z.shiftr z 1) <= vz_2) ” &&
  “ ((0 : Int) <= (bz + 1)) ” &&
  “ ((bz + 1) <= 30) ” &&
  “ (BitScanState vz_2 (Z.shiftr z 1) (bz + 1)) ” &&
  “ (NoEqualBitTriplePrefix values i) ”
  &&  (intArray.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (z > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (x = 1)) (PreH13 : (y = 1)) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : ((0 : Int) <= bx)) (PreH21 : (bx <= 30)) (PreH22 : (BitScanState vx x bx)) (PreH23 : ((0 : Int) <= by_count)) (PreH24 : (by_count <= 30)) (PreH25 : (BitScanState vy y by_count)) (PreH26 : (1 <= z)) (PreH27 : (z <= vz)) (PreH28 : ((0 : Int) <= bz)) (PreH29 : (bz <= 30)) (PreH30 : (BitScanState vz z bz)) (PreH31 : (NoEqualBitTriplePrefix values i)) ,
  TT && emp 
|--
  “ (BitScanState vz (Z.shiftr z 1) (bz + 1)) ” &&
  “ ((bz + 1) <= 30) ” &&
  “ ((Z.shiftr z 1) <= vz) ” &&
  “ (1 <= (Z.shiftr z 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (z > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (x = 1)) (PreH13 : (y = 1)) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : ((0 : Int) <= bx)) (PreH21 : (bx <= 30)) (PreH22 : (BitScanState vx x bx)) (PreH23 : ((0 : Int) <= by_count)) (PreH24 : (by_count <= 30)) (PreH25 : (BitScanState vy y by_count)) (PreH26 : (1 <= z)) (PreH27 : (z <= vz)) (PreH28 : ((0 : Int) <= bz)) (PreH29 : (bz <= 30)) (PreH30 : (BitScanState vz z bz)) (PreH31 : (NoEqualBitTriplePrefix values i)) ,
  (BitScanState vz (Z.shiftr z 1) (bz + 1))

noncomputable def solver_entail_wit_7_split_goal_2 : Prop :=
  forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (z > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (x = 1)) (PreH13 : (y = 1)) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : ((0 : Int) <= bx)) (PreH21 : (bx <= 30)) (PreH22 : (BitScanState vx x bx)) (PreH23 : ((0 : Int) <= by_count)) (PreH24 : (by_count <= 30)) (PreH25 : (BitScanState vy y by_count)) (PreH26 : (1 <= z)) (PreH27 : (z <= vz)) (PreH28 : ((0 : Int) <= bz)) (PreH29 : (bz <= 30)) (PreH30 : (BitScanState vz z bz)) (PreH31 : (NoEqualBitTriplePrefix values i)) ,
  ((bz + 1) <= 30)

noncomputable def solver_entail_wit_7_split_goal_3 : Prop :=
  forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (z > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (x = 1)) (PreH13 : (y = 1)) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : ((0 : Int) <= bx)) (PreH21 : (bx <= 30)) (PreH22 : (BitScanState vx x bx)) (PreH23 : ((0 : Int) <= by_count)) (PreH24 : (by_count <= 30)) (PreH25 : (BitScanState vy y by_count)) (PreH26 : (1 <= z)) (PreH27 : (z <= vz)) (PreH28 : ((0 : Int) <= bz)) (PreH29 : (bz <= 30)) (PreH30 : (BitScanState vz z bz)) (PreH31 : (NoEqualBitTriplePrefix values i)) ,
  ((Z.shiftr z 1) <= vz)

noncomputable def solver_entail_wit_7_split_goal_4 : Prop :=
  forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (z > 1)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : ((i + 1) < n)) (PreH9 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH10 : (vy = (Znth i values (0 : Int)))) (PreH11 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH12 : (x = 1)) (PreH13 : (y = 1)) (PreH14 : (1 <= vx)) (PreH15 : (vx <= 1000000000)) (PreH16 : (1 <= vy)) (PreH17 : (vy <= 1000000000)) (PreH18 : (1 <= vz)) (PreH19 : (vz <= 1000000000)) (PreH20 : ((0 : Int) <= bx)) (PreH21 : (bx <= 30)) (PreH22 : (BitScanState vx x bx)) (PreH23 : ((0 : Int) <= by_count)) (PreH24 : (by_count <= 30)) (PreH25 : (BitScanState vy y by_count)) (PreH26 : (1 <= z)) (PreH27 : (z <= vz)) (PreH28 : ((0 : Int) <= bz)) (PreH29 : (bz <= 30)) (PreH30 : (BitScanState vz z bz)) (PreH31 : (NoEqualBitTriplePrefix values i)) ,
  (1 <= (Z.shiftr z 1))

noncomputable def solver_entail_wit_8_1 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (bx ≠ by_count)) (PreH2 : (z <= 1)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : (1 <= i)) (PreH9 : ((i + 1) < n)) (PreH10 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH11 : (vy = (Znth i values (0 : Int)))) (PreH12 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH13 : (x = 1)) (PreH14 : (y = 1)) (PreH15 : (1 <= vx)) (PreH16 : (vx <= 1000000000)) (PreH17 : (1 <= vy)) (PreH18 : (vy <= 1000000000)) (PreH19 : (1 <= vz)) (PreH20 : (vz <= 1000000000)) (PreH21 : ((0 : Int) <= bx)) (PreH22 : (bx <= 30)) (PreH23 : (BitScanState vx x bx)) (PreH24 : ((0 : Int) <= by_count)) (PreH25 : (by_count <= 30)) (PreH26 : (BitScanState vy y by_count)) (PreH27 : (1 <= z)) (PreH28 : (z <= vz)) (PreH29 : ((0 : Int) <= bz)) (PreH30 : (bz <= 30)) (PreH31 : (BitScanState vz z bz)) (PreH32 : (NoEqualBitTriplePrefix values i)) ,
  (intArray.full a n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ (NoEqualBitTriplePrefix values (i + 1)) ”
  &&  (intArray.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (bx ≠ by_count)) (PreH2 : (z <= 1)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : (1 <= i)) (PreH9 : ((i + 1) < n)) (PreH10 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH11 : (vy = (Znth i values (0 : Int)))) (PreH12 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH13 : (x = 1)) (PreH14 : (y = 1)) (PreH15 : (1 <= vx)) (PreH16 : (vx <= 1000000000)) (PreH17 : (1 <= vy)) (PreH18 : (vy <= 1000000000)) (PreH19 : (1 <= vz)) (PreH20 : (vz <= 1000000000)) (PreH21 : ((0 : Int) <= bx)) (PreH22 : (bx <= 30)) (PreH23 : (BitScanState vx x bx)) (PreH24 : ((0 : Int) <= by_count)) (PreH25 : (by_count <= 30)) (PreH26 : (BitScanState vy y by_count)) (PreH27 : (1 <= z)) (PreH28 : (z <= vz)) (PreH29 : ((0 : Int) <= bz)) (PreH30 : (bz <= 30)) (PreH31 : (BitScanState vz z bz)) (PreH32 : (NoEqualBitTriplePrefix values i)) ,
  TT && emp 
|--
  “ (NoEqualBitTriplePrefix values (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_1_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (bx ≠ by_count)) (PreH2 : (z <= 1)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : (1 <= i)) (PreH9 : ((i + 1) < n)) (PreH10 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH11 : (vy = (Znth i values (0 : Int)))) (PreH12 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH13 : (x = 1)) (PreH14 : (y = 1)) (PreH15 : (1 <= vx)) (PreH16 : (vx <= 1000000000)) (PreH17 : (1 <= vy)) (PreH18 : (vy <= 1000000000)) (PreH19 : (1 <= vz)) (PreH20 : (vz <= 1000000000)) (PreH21 : ((0 : Int) <= bx)) (PreH22 : (bx <= 30)) (PreH23 : (BitScanState vx x bx)) (PreH24 : ((0 : Int) <= by_count)) (PreH25 : (by_count <= 30)) (PreH26 : (BitScanState vy y by_count)) (PreH27 : (1 <= z)) (PreH28 : (z <= vz)) (PreH29 : ((0 : Int) <= bz)) (PreH30 : (bz <= 30)) (PreH31 : (BitScanState vz z bz)) (PreH32 : (NoEqualBitTriplePrefix values i)) ,
  (NoEqualBitTriplePrefix values (i + 1))

noncomputable def solver_entail_wit_8_2 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (by_count ≠ bz)) (PreH2 : (bx = by_count)) (PreH3 : (z <= 1)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH9 : (1 <= i)) (PreH10 : ((i + 1) < n)) (PreH11 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH12 : (vy = (Znth i values (0 : Int)))) (PreH13 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH14 : (x = 1)) (PreH15 : (y = 1)) (PreH16 : (1 <= vx)) (PreH17 : (vx <= 1000000000)) (PreH18 : (1 <= vy)) (PreH19 : (vy <= 1000000000)) (PreH20 : (1 <= vz)) (PreH21 : (vz <= 1000000000)) (PreH22 : ((0 : Int) <= bx)) (PreH23 : (bx <= 30)) (PreH24 : (BitScanState vx x bx)) (PreH25 : ((0 : Int) <= by_count)) (PreH26 : (by_count <= 30)) (PreH27 : (BitScanState vy y by_count)) (PreH28 : (1 <= z)) (PreH29 : (z <= vz)) (PreH30 : ((0 : Int) <= bz)) (PreH31 : (bz <= 30)) (PreH32 : (BitScanState vz z bz)) (PreH33 : (NoEqualBitTriplePrefix values i)) ,
  (intArray.full a n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ (NoEqualBitTriplePrefix values (i + 1)) ”
  &&  (intArray.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (by_count ≠ bz)) (PreH2 : (bx = by_count)) (PreH3 : (z <= 1)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH9 : (1 <= i)) (PreH10 : ((i + 1) < n)) (PreH11 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH12 : (vy = (Znth i values (0 : Int)))) (PreH13 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH14 : (x = 1)) (PreH15 : (y = 1)) (PreH16 : (1 <= vx)) (PreH17 : (vx <= 1000000000)) (PreH18 : (1 <= vy)) (PreH19 : (vy <= 1000000000)) (PreH20 : (1 <= vz)) (PreH21 : (vz <= 1000000000)) (PreH22 : ((0 : Int) <= bx)) (PreH23 : (bx <= 30)) (PreH24 : (BitScanState vx x bx)) (PreH25 : ((0 : Int) <= by_count)) (PreH26 : (by_count <= 30)) (PreH27 : (BitScanState vy y by_count)) (PreH28 : (1 <= z)) (PreH29 : (z <= vz)) (PreH30 : ((0 : Int) <= bz)) (PreH31 : (bz <= 30)) (PreH32 : (BitScanState vz z bz)) (PreH33 : (NoEqualBitTriplePrefix values i)) ,
  TT && emp 
|--
  “ (NoEqualBitTriplePrefix values (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_2_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (by_count ≠ bz)) (PreH2 : (bx = by_count)) (PreH3 : (z <= 1)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH9 : (1 <= i)) (PreH10 : ((i + 1) < n)) (PreH11 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH12 : (vy = (Znth i values (0 : Int)))) (PreH13 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH14 : (x = 1)) (PreH15 : (y = 1)) (PreH16 : (1 <= vx)) (PreH17 : (vx <= 1000000000)) (PreH18 : (1 <= vy)) (PreH19 : (vy <= 1000000000)) (PreH20 : (1 <= vz)) (PreH21 : (vz <= 1000000000)) (PreH22 : ((0 : Int) <= bx)) (PreH23 : (bx <= 30)) (PreH24 : (BitScanState vx x bx)) (PreH25 : ((0 : Int) <= by_count)) (PreH26 : (by_count <= 30)) (PreH27 : (BitScanState vy y by_count)) (PreH28 : (1 <= z)) (PreH29 : (z <= vz)) (PreH30 : ((0 : Int) <= bz)) (PreH31 : (bz <= 30)) (PreH32 : (BitScanState vz z bz)) (PreH33 : (NoEqualBitTriplePrefix values i)) ,
  (NoEqualBitTriplePrefix values (i + 1))

noncomputable def solver_entail_wit_9 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (i : Int) ,
forall (PreH1 : (n <= 60)) (PreH2 : ((i + 1) >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : (1 <= i)) (PreH9 : (i <= (n - 1))) (PreH10 : (NoEqualBitTriplePrefix values i)) ,
  (intArray.full ( &( "pre" ) ) 64 ((@repeat_Z Int) ((0 : Int)) (64)))
  ** (intArray.full a n values)
|--
  EX prefixes : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 60) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (PrefixXorTable values prefixes (0 : Int)) ”
  &&  (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
) ∨
(
forall (values : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (n <= 60)) (PreH2 : ((i + 1) >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : (1 <= i)) (PreH9 : (i <= (n - 1))) (PreH10 : (NoEqualBitTriplePrefix values i)) ,
  TT && emp 
|--
  “ (PrefixXorTable values ((@repeat_Z Int) ((0 : Int)) (64)) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (n <= 60)) (PreH2 : ((i + 1) >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : (1 <= i)) (PreH9 : (i <= (n - 1))) (PreH10 : (NoEqualBitTriplePrefix values i)) ,
  (PrefixXorTable values ((@repeat_Z Int) ((0 : Int)) (64)) (0 : Int))

noncomputable def solver_entail_wit_10 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (PrefixXorTable values prefixes i)) ,
  (intArray.full ( &( "pre" ) ) 64 ((@replace_Znth Int) ((i + 1)) ((Z.lxor (Znth i prefixes (0 : Int)) (Znth i values (0 : Int)))) (prefixes)))
  ** (intArray.full a n values)
|--
  EX prefixes_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 60) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (PrefixXorTable values prefixes_2 (i + 1)) ”
  &&  (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes_2)
) ∨
(
forall (values : (List Int)) (n : Int) (prefixes : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (PrefixXorTable values prefixes i)) ,
  TT && emp 
|--
  “ (PrefixXorTable values ((@replace_Znth Int) ((i + 1)) ((Z.lxor (Znth i prefixes (0 : Int)) (Znth i values (0 : Int)))) (prefixes)) (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (prefixes : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (PrefixXorTable values prefixes i)) ,
  (PrefixXorTable values ((@replace_Znth Int) ((i + 1)) ((Z.lxor (Znth i prefixes (0 : Int)) (Znth i values (0 : Int)))) (prefixes)) (i + 1))

noncomputable def solver_entail_wit_11 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (PrefixXorTable values prefixes i)) ,
  (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  EX prefixes_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 60) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= INT_MAX) ” &&
  “ (INT_MAX <= INT_MAX) ” &&
  “ (PrefixXorTable values prefixes_2 n) ” &&
  “ (BruteSearchState values (0 : Int) (0 : Int) ((0 : Int) + 1) INT_MAX) ”
  &&  (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes_2)
) ∨
(
forall (values : (List Int)) (n : Int) (prefixes : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (PrefixXorTable values prefixes i)) ,
  TT && emp 
|--
  “ (BruteSearchState values (0 : Int) (0 : Int) ((0 : Int) + 1) INT_MAX) ” &&
  “ (PrefixXorTable values prefixes n) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (prefixes : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (PrefixXorTable values prefixes i)) ,
  (BruteSearchState values (0 : Int) (0 : Int) ((0 : Int) + 1) INT_MAX)

noncomputable def solver_entail_wit_11_split_goal_2 : Prop :=
  forall (values : (List Int)) (n : Int) (prefixes : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (PrefixXorTable values prefixes i)) ,
  (PrefixXorTable values prefixes n)

noncomputable def solver_entail_wit_12 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (ans : Int) ,
forall (PreH1 : (l < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= n)) (PreH9 : ((0 : Int) <= ans)) (PreH10 : (ans <= INT_MAX)) (PreH11 : (PrefixXorTable values prefixes n)) (PreH12 : (BruteSearchState values l l (l + 1) ans)) ,
  (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  EX prefixes_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 60) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l < n) ” &&
  “ (l <= l) ” &&
  “ (l <= (n - 1)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= INT_MAX) ” &&
  “ (PrefixXorTable values prefixes_2 n) ” &&
  “ (BruteSearchState values l l (l + 1) ans) ”
  &&  (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes_2)

noncomputable def solver_entail_wit_13 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (ans : Int) ,
forall (PreH1 : ((mid + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l < n)) (PreH9 : (l <= mid)) (PreH10 : (mid <= (n - 1))) (PreH11 : ((0 : Int) <= ans)) (PreH12 : (ans <= INT_MAX)) (PreH13 : (PrefixXorTable values prefixes n)) (PreH14 : (BruteSearchState values l mid (mid + 1) ans)) ,
  (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  EX prefixes_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 60) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= mid) ” &&
  “ ((mid + 1) < n) ” &&
  “ ((mid + 1) <= (mid + 1)) ” &&
  “ ((mid + 1) <= n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= INT_MAX) ” &&
  “ (PrefixXorTable values prefixes_2 n) ” &&
  “ (BruteSearchState values l mid (mid + 1) ans) ”
  &&  (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes_2)

noncomputable def solver_entail_wit_14 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (ans : Int) ,
forall (PreH1 : ((mid + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l < n)) (PreH9 : (l <= mid)) (PreH10 : (mid <= (n - 1))) (PreH11 : ((0 : Int) <= ans)) (PreH12 : (ans <= INT_MAX)) (PreH13 : (PrefixXorTable values prefixes n)) (PreH14 : (BruteSearchState values l mid (mid + 1) ans)) ,
  (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  EX prefixes_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 60) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ ((0 : Int) <= (l + 1)) ” &&
  “ ((l + 1) <= n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= INT_MAX) ” &&
  “ (PrefixXorTable values prefixes_2 n) ” &&
  “ (BruteSearchState values (l + 1) (l + 1) ((l + 1) + 1) ans) ”
  &&  (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes_2)
) ∨
(
forall (values : (List Int)) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (ans : Int) ,
forall (PreH1 : ((mid + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l < n)) (PreH9 : (l <= mid)) (PreH10 : (mid <= (n - 1))) (PreH11 : ((0 : Int) <= ans)) (PreH12 : (ans <= INT_MAX)) (PreH13 : (PrefixXorTable values prefixes n)) (PreH14 : (BruteSearchState values l mid (mid + 1) ans)) ,
  TT && emp 
|--
  “ (BruteSearchState values (l + 1) (l + 1) ((l + 1) + 1) ans) ”
  &&  emp
)

noncomputable def solver_entail_wit_14_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (ans : Int) ,
forall (PreH1 : ((mid + 1) >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l < n)) (PreH9 : (l <= mid)) (PreH10 : (mid <= (n - 1))) (PreH11 : ((0 : Int) <= ans)) (PreH12 : (ans <= INT_MAX)) (PreH13 : (PrefixXorTable values prefixes n)) (PreH14 : (BruteSearchState values l mid (mid + 1) ans)) ,
  (BruteSearchState values (l + 1) (l + 1) ((l + 1) + 1) ans)

noncomputable def solver_entail_wit_15 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (r >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= mid)) (PreH9 : ((mid + 1) < n)) (PreH10 : ((mid + 1) <= r)) (PreH11 : (r <= n)) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans <= INT_MAX)) (PreH14 : (PrefixXorTable values prefixes n)) (PreH15 : (BruteSearchState values l mid r ans)) ,
  (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  EX prefixes_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 60) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l < n) ” &&
  “ (l <= (mid + 1)) ” &&
  “ ((mid + 1) <= (n - 1)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= INT_MAX) ” &&
  “ (PrefixXorTable values prefixes_2 n) ” &&
  “ (BruteSearchState values l (mid + 1) ((mid + 1) + 1) ans) ”
  &&  (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes_2)
) ∨
(
forall (values : (List Int)) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (r >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= mid)) (PreH9 : ((mid + 1) < n)) (PreH10 : ((mid + 1) <= r)) (PreH11 : (r <= n)) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans <= INT_MAX)) (PreH14 : (PrefixXorTable values prefixes n)) (PreH15 : (BruteSearchState values l mid r ans)) ,
  TT && emp 
|--
  “ (BruteSearchState values l (mid + 1) ((mid + 1) + 1) ans) ”
  &&  emp
)

noncomputable def solver_entail_wit_15_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (r >= n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= mid)) (PreH9 : ((mid + 1) < n)) (PreH10 : ((mid + 1) <= r)) (PreH11 : (r <= n)) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans <= INT_MAX)) (PreH14 : (PrefixXorTable values prefixes n)) (PreH15 : (BruteSearchState values l mid r ans)) ,
  (BruteSearchState values l (mid + 1) ((mid + 1) + 1) ans)

noncomputable def solver_entail_wit_16_1 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (((r - l) - 1) < ans)) (PreH2 : ((Z.lxor (Znth (mid + 1) prefixes (0 : Int)) (Znth l prefixes (0 : Int))) > (Z.lxor (Znth (r + 1) prefixes (0 : Int)) (Znth (mid + 1) prefixes (0 : Int))))) (PreH3 : (r < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 60)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l <= mid)) (PreH11 : ((mid + 1) < n)) (PreH12 : ((mid + 1) <= r)) (PreH13 : (r <= n)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= INT_MAX)) (PreH16 : (PrefixXorTable values prefixes n)) (PreH17 : (BruteSearchState values l mid r ans)) ,
  (intArray.full ( &( "pre" ) ) 64 prefixes)
  ** (intArray.full a n values)
|--
  EX prefixes_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 60) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= mid) ” &&
  “ ((mid + 1) < n) ” &&
  “ ((mid + 1) <= (r + 1)) ” &&
  “ ((r + 1) <= n) ” &&
  “ ((0 : Int) <= ((r - l) - 1)) ” &&
  “ (((r - l) - 1) <= INT_MAX) ” &&
  “ (PrefixXorTable values prefixes_2 n) ” &&
  “ (BruteSearchState values l mid (r + 1) ((r - l) - 1)) ”
  &&  (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes_2)
) ∨
(
forall (values : (List Int)) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (((r - l) - 1) < ans)) (PreH2 : ((Z.lxor (Znth (mid + 1) prefixes (0 : Int)) (Znth l prefixes (0 : Int))) > (Z.lxor (Znth (r + 1) prefixes (0 : Int)) (Znth (mid + 1) prefixes (0 : Int))))) (PreH3 : (r < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 60)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l <= mid)) (PreH11 : ((mid + 1) < n)) (PreH12 : ((mid + 1) <= r)) (PreH13 : (r <= n)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= INT_MAX)) (PreH16 : (PrefixXorTable values prefixes n)) (PreH17 : (BruteSearchState values l mid r ans)) ,
  TT && emp 
|--
  “ (BruteSearchState values l mid (r + 1) ((r - l) - 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_16_1_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (((r - l) - 1) < ans)) (PreH2 : ((Z.lxor (Znth (mid + 1) prefixes (0 : Int)) (Znth l prefixes (0 : Int))) > (Z.lxor (Znth (r + 1) prefixes (0 : Int)) (Znth (mid + 1) prefixes (0 : Int))))) (PreH3 : (r < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 60)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l <= mid)) (PreH11 : ((mid + 1) < n)) (PreH12 : ((mid + 1) <= r)) (PreH13 : (r <= n)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= INT_MAX)) (PreH16 : (PrefixXorTable values prefixes n)) (PreH17 : (BruteSearchState values l mid r ans)) ,
  (BruteSearchState values l mid (r + 1) ((r - l) - 1))

noncomputable def solver_entail_wit_16_2 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : ((Z.lxor (Znth (mid + 1) prefixes (0 : Int)) (Znth l prefixes (0 : Int))) <= (Z.lxor (Znth (r + 1) prefixes (0 : Int)) (Znth (mid + 1) prefixes (0 : Int))))) (PreH2 : (r < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 60)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : ((0 : Int) <= l)) (PreH9 : (l <= mid)) (PreH10 : ((mid + 1) < n)) (PreH11 : ((mid + 1) <= r)) (PreH12 : (r <= n)) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= INT_MAX)) (PreH15 : (PrefixXorTable values prefixes n)) (PreH16 : (BruteSearchState values l mid r ans)) ,
  (intArray.full ( &( "pre" ) ) 64 prefixes)
  ** (intArray.full a n values)
|--
  EX prefixes_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 60) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= mid) ” &&
  “ ((mid + 1) < n) ” &&
  “ ((mid + 1) <= (r + 1)) ” &&
  “ ((r + 1) <= n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= INT_MAX) ” &&
  “ (PrefixXorTable values prefixes_2 n) ” &&
  “ (BruteSearchState values l mid (r + 1) ans) ”
  &&  (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes_2)
) ∨
(
forall (values : (List Int)) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : ((Z.lxor (Znth (mid + 1) prefixes (0 : Int)) (Znth l prefixes (0 : Int))) <= (Z.lxor (Znth (r + 1) prefixes (0 : Int)) (Znth (mid + 1) prefixes (0 : Int))))) (PreH2 : (r < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 60)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : ((0 : Int) <= l)) (PreH9 : (l <= mid)) (PreH10 : ((mid + 1) < n)) (PreH11 : ((mid + 1) <= r)) (PreH12 : (r <= n)) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= INT_MAX)) (PreH15 : (PrefixXorTable values prefixes n)) (PreH16 : (BruteSearchState values l mid r ans)) ,
  TT && emp 
|--
  “ (BruteSearchState values l mid (r + 1) ans) ”
  &&  emp
)

noncomputable def solver_entail_wit_16_2_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : ((Z.lxor (Znth (mid + 1) prefixes (0 : Int)) (Znth l prefixes (0 : Int))) <= (Z.lxor (Znth (r + 1) prefixes (0 : Int)) (Znth (mid + 1) prefixes (0 : Int))))) (PreH2 : (r < n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 60)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : ((0 : Int) <= l)) (PreH9 : (l <= mid)) (PreH10 : ((mid + 1) < n)) (PreH11 : ((mid + 1) <= r)) (PreH12 : (r <= n)) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans <= INT_MAX)) (PreH15 : (PrefixXorTable values prefixes n)) (PreH16 : (BruteSearchState values l mid r ans)) ,
  (BruteSearchState values l mid (r + 1) ans)

noncomputable def solver_entail_wit_16_3 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (((r - l) - 1) >= ans)) (PreH2 : ((Z.lxor (Znth (mid + 1) prefixes (0 : Int)) (Znth l prefixes (0 : Int))) > (Z.lxor (Znth (r + 1) prefixes (0 : Int)) (Znth (mid + 1) prefixes (0 : Int))))) (PreH3 : (r < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 60)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l <= mid)) (PreH11 : ((mid + 1) < n)) (PreH12 : ((mid + 1) <= r)) (PreH13 : (r <= n)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= INT_MAX)) (PreH16 : (PrefixXorTable values prefixes n)) (PreH17 : (BruteSearchState values l mid r ans)) ,
  (intArray.full ( &( "pre" ) ) 64 prefixes)
  ** (intArray.full a n values)
|--
  EX prefixes_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 60) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= mid) ” &&
  “ ((mid + 1) < n) ” &&
  “ ((mid + 1) <= (r + 1)) ” &&
  “ ((r + 1) <= n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= INT_MAX) ” &&
  “ (PrefixXorTable values prefixes_2 n) ” &&
  “ (BruteSearchState values l mid (r + 1) ans) ”
  &&  (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes_2)
) ∨
(
forall (values : (List Int)) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (((r - l) - 1) >= ans)) (PreH2 : ((Z.lxor (Znth (mid + 1) prefixes (0 : Int)) (Znth l prefixes (0 : Int))) > (Z.lxor (Znth (r + 1) prefixes (0 : Int)) (Znth (mid + 1) prefixes (0 : Int))))) (PreH3 : (r < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 60)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l <= mid)) (PreH11 : ((mid + 1) < n)) (PreH12 : ((mid + 1) <= r)) (PreH13 : (r <= n)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= INT_MAX)) (PreH16 : (PrefixXorTable values prefixes n)) (PreH17 : (BruteSearchState values l mid r ans)) ,
  TT && emp 
|--
  “ (BruteSearchState values l mid (r + 1) ans) ”
  &&  emp
)

noncomputable def solver_entail_wit_16_3_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (((r - l) - 1) >= ans)) (PreH2 : ((Z.lxor (Znth (mid + 1) prefixes (0 : Int)) (Znth l prefixes (0 : Int))) > (Z.lxor (Znth (r + 1) prefixes (0 : Int)) (Znth (mid + 1) prefixes (0 : Int))))) (PreH3 : (r < n)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 60)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l <= mid)) (PreH11 : ((mid + 1) < n)) (PreH12 : ((mid + 1) <= r)) (PreH13 : (r <= n)) (PreH14 : ((0 : Int) <= ans)) (PreH15 : (ans <= INT_MAX)) (PreH16 : (PrefixXorTable values prefixes n)) (PreH17 : (BruteSearchState values l mid r ans)) ,
  (BruteSearchState values l mid (r + 1) ans)

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (ans : Int) ,
forall (PreH1 : (ans = INT_MAX)) (PreH2 : (l >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 60)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : ((0 : Int) <= l)) (PreH9 : (l <= n)) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= INT_MAX)) (PreH12 : (PrefixXorTable values prefixes n)) (PreH13 : (BruteSearchState values l l (l + 1) ans)) ,
  (intArray.full a n values)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P067_1415D_xor_gun_lib.Spec  values (-1)) ”
  &&  (intArray.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (prefixes : (List Int)) (l : Int) (ans : Int) ,
forall (PreH1 : (ans = INT_MAX)) (PreH2 : (l >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 60)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : ((0 : Int) <= l)) (PreH9 : (l <= n)) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= INT_MAX)) (PreH12 : (PrefixXorTable values prefixes n)) (PreH13 : (BruteSearchState values l l (l + 1) ans)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P067_1415D_xor_gun_lib.Spec  values (-1)) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (prefixes : (List Int)) (l : Int) (ans : Int) ,
forall (PreH1 : (ans = INT_MAX)) (PreH2 : (l >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 60)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : ((0 : Int) <= l)) (PreH9 : (l <= n)) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= INT_MAX)) (PreH12 : (PrefixXorTable values prefixes n)) (PreH13 : (BruteSearchState values l l (l + 1) ans)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P067_1415D_xor_gun_lib.Spec  values (-1))

noncomputable def solver_return_wit_2 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (ans : Int) ,
forall (PreH1 : (ans ≠ INT_MAX)) (PreH2 : (l >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 60)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : ((0 : Int) <= l)) (PreH9 : (l <= n)) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= INT_MAX)) (PreH12 : (PrefixXorTable values prefixes n)) (PreH13 : (BruteSearchState values l l (l + 1) ans)) ,
  (intArray.full a n values)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P067_1415D_xor_gun_lib.Spec  values ans) ”
  &&  (intArray.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (prefixes : (List Int)) (l : Int) (ans : Int) ,
forall (PreH1 : (ans ≠ INT_MAX)) (PreH2 : (l >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 60)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : ((0 : Int) <= l)) (PreH9 : (l <= n)) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= INT_MAX)) (PreH12 : (PrefixXorTable values prefixes n)) (PreH13 : (BruteSearchState values l l (l + 1) ans)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P067_1415D_xor_gun_lib.Spec  values ans) ”
  &&  emp
)

noncomputable def solver_return_wit_2_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (prefixes : (List Int)) (l : Int) (ans : Int) ,
forall (PreH1 : (ans ≠ INT_MAX)) (PreH2 : (l >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 60)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : ((0 : Int) <= l)) (PreH9 : (l <= n)) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= INT_MAX)) (PreH12 : (PrefixXorTable values prefixes n)) (PreH13 : (BruteSearchState values l l (l + 1) ans)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P067_1415D_xor_gun_lib.Spec  values ans)

noncomputable def solver_return_wit_3 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (i : Int) ,
forall (PreH1 : (n > 60)) (PreH2 : ((i + 1) >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : (1 <= i)) (PreH9 : (i <= (n - 1))) (PreH10 : (NoEqualBitTriplePrefix values i)) ,
  (intArray.full a n values)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P067_1415D_xor_gun_lib.Spec  values 1) ”
  &&  (intArray.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (n > 60)) (PreH2 : ((i + 1) >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : (1 <= i)) (PreH9 : (i <= (n - 1))) (PreH10 : (NoEqualBitTriplePrefix values i)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P067_1415D_xor_gun_lib.Spec  values 1) ”
  &&  emp
)

noncomputable def solver_return_wit_3_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (n > 60)) (PreH2 : ((i + 1) >= n)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH8 : (1 <= i)) (PreH9 : (i <= (n - 1))) (PreH10 : (NoEqualBitTriplePrefix values i)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P067_1415D_xor_gun_lib.Spec  values 1)

noncomputable def solver_return_wit_4 : Prop :=
  (
forall (values : (List Int)) (a : Int) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (by_count = bz)) (PreH2 : (bx = by_count)) (PreH3 : (z <= 1)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH9 : (1 <= i)) (PreH10 : ((i + 1) < n)) (PreH11 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH12 : (vy = (Znth i values (0 : Int)))) (PreH13 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH14 : (x = 1)) (PreH15 : (y = 1)) (PreH16 : (1 <= vx)) (PreH17 : (vx <= 1000000000)) (PreH18 : (1 <= vy)) (PreH19 : (vy <= 1000000000)) (PreH20 : (1 <= vz)) (PreH21 : (vz <= 1000000000)) (PreH22 : ((0 : Int) <= bx)) (PreH23 : (bx <= 30)) (PreH24 : (BitScanState vx x bx)) (PreH25 : ((0 : Int) <= by_count)) (PreH26 : (by_count <= 30)) (PreH27 : (BitScanState vy y by_count)) (PreH28 : (1 <= z)) (PreH29 : (z <= vz)) (PreH30 : ((0 : Int) <= bz)) (PreH31 : (bz <= 30)) (PreH32 : (BitScanState vz z bz)) (PreH33 : (NoEqualBitTriplePrefix values i)) ,
  (intArray.full a n values)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P067_1415D_xor_gun_lib.Spec  values 1) ”
  &&  (intArray.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (by_count = bz)) (PreH2 : (bx = by_count)) (PreH3 : (z <= 1)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH9 : (1 <= i)) (PreH10 : ((i + 1) < n)) (PreH11 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH12 : (vy = (Znth i values (0 : Int)))) (PreH13 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH14 : (x = 1)) (PreH15 : (y = 1)) (PreH16 : (1 <= vx)) (PreH17 : (vx <= 1000000000)) (PreH18 : (1 <= vy)) (PreH19 : (vy <= 1000000000)) (PreH20 : (1 <= vz)) (PreH21 : (vz <= 1000000000)) (PreH22 : ((0 : Int) <= bx)) (PreH23 : (bx <= 30)) (PreH24 : (BitScanState vx x bx)) (PreH25 : ((0 : Int) <= by_count)) (PreH26 : (by_count <= 30)) (PreH27 : (BitScanState vy y by_count)) (PreH28 : (1 <= z)) (PreH29 : (z <= vz)) (PreH30 : ((0 : Int) <= bz)) (PreH31 : (bz <= 30)) (PreH32 : (BitScanState vz z bz)) (PreH33 : (NoEqualBitTriplePrefix values i)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P067_1415D_xor_gun_lib.Spec  values 1) ”
  &&  emp
)

noncomputable def solver_return_wit_4_split_goal_1 : Prop :=
  forall (values : (List Int)) (n : Int) (vx : Int) (vy : Int) (vz : Int) (i : Int) (x : Int) (y : Int) (bx : Int) (by_count : Int) (z : Int) (bz : Int) ,
forall (PreH1 : (by_count = bz)) (PreH2 : (bx = by_count)) (PreH3 : (z <= 1)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH9 : (1 <= i)) (PreH10 : ((i + 1) < n)) (PreH11 : (vx = (Znth (i - 1) values (0 : Int)))) (PreH12 : (vy = (Znth i values (0 : Int)))) (PreH13 : (vz = (Znth (i + 1) values (0 : Int)))) (PreH14 : (x = 1)) (PreH15 : (y = 1)) (PreH16 : (1 <= vx)) (PreH17 : (vx <= 1000000000)) (PreH18 : (1 <= vy)) (PreH19 : (vy <= 1000000000)) (PreH20 : (1 <= vz)) (PreH21 : (vz <= 1000000000)) (PreH22 : ((0 : Int) <= bx)) (PreH23 : (bx <= 30)) (PreH24 : (BitScanState vx x bx)) (PreH25 : ((0 : Int) <= by_count)) (PreH26 : (by_count <= 30)) (PreH27 : (BitScanState vy y by_count)) (PreH28 : (1 <= z)) (PreH29 : (z <= vz)) (PreH30 : ((0 : Int) <= bz)) (PreH31 : (bz <= 30)) (PreH32 : (BitScanState vz z bz)) (PreH33 : (NoEqualBitTriplePrefix values i)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P067_1415D_xor_gun_lib.Spec  values 1)

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : (NoEqualBitTriplePrefix values i)) ,
  (intArray.full a n values)
|--
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (NoEqualBitTriplePrefix values i) ”
  &&  (((a + ((i + 1) * sizeof(INT)))) # Int |-> ((Znth (i + 1) values (0 : Int))))
  ** (intArray.missing_i a (i + 1) (0 : Int) n values)

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : (NoEqualBitTriplePrefix values i)) ,
  (intArray.full a n values)
|--
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (NoEqualBitTriplePrefix values i) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i values (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n values)

noncomputable def solver_partial_solve_wit_3 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : (1 <= i)) (PreH8 : (i <= (n - 1))) (PreH9 : (NoEqualBitTriplePrefix values i)) ,
  (intArray.full a n values)
|--
  “ ((i + 1) < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (NoEqualBitTriplePrefix values i) ”
  &&  (((a + ((i - 1) * sizeof(INT)))) # Int |-> ((Znth (i - 1) values (0 : Int))))
  ** (intArray.missing_i a (i - 1) (0 : Int) n values)

noncomputable def solver_partial_solve_wit_4 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (PrefixXorTable values prefixes i)) ,
  (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 60) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (PrefixXorTable values prefixes i) ”
  &&  (((( &( "pre" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth i prefixes (0 : Int))))
  ** (intArray.missing_i ( &( "pre" ) ) i (0 : Int) 64 prefixes)
  ** (intArray.full a n values)

noncomputable def solver_partial_solve_wit_5 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (PrefixXorTable values prefixes i)) ,
  (intArray.full ( &( "pre" ) ) 64 prefixes)
  ** (intArray.full a n values)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 60) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (PrefixXorTable values prefixes i) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i values (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)

noncomputable def solver_partial_solve_wit_6 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (PrefixXorTable values prefixes i)) ,
  (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 60) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (PrefixXorTable values prefixes i) ”
  &&  (((( &( "pre" ) ) + ((i + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "pre" ) ) (i + 1) (0 : Int) 64 prefixes)
  ** (intArray.full a n values)

noncomputable def solver_partial_solve_wit_7 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (r < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= mid)) (PreH9 : ((mid + 1) < n)) (PreH10 : ((mid + 1) <= r)) (PreH11 : (r <= n)) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans <= INT_MAX)) (PreH14 : (PrefixXorTable values prefixes n)) (PreH15 : (BruteSearchState values l mid r ans)) ,
  (intArray.full a n values)
  ** (intArray.full ( &( "pre" ) ) 64 prefixes)
|--
  “ (r < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 60) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= mid) ” &&
  “ ((mid + 1) < n) ” &&
  “ ((mid + 1) <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= INT_MAX) ” &&
  “ (PrefixXorTable values prefixes n) ” &&
  “ (BruteSearchState values l mid r ans) ”
  &&  (((( &( "pre" ) ) + ((mid + 1) * sizeof(INT)))) # Int |-> ((Znth (mid + 1) prefixes (0 : Int))))
  ** (intArray.missing_i ( &( "pre" ) ) (mid + 1) (0 : Int) 64 prefixes)
  ** (intArray.full a n values)

noncomputable def solver_partial_solve_wit_8 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (r < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= mid)) (PreH9 : ((mid + 1) < n)) (PreH10 : ((mid + 1) <= r)) (PreH11 : (r <= n)) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans <= INT_MAX)) (PreH14 : (PrefixXorTable values prefixes n)) (PreH15 : (BruteSearchState values l mid r ans)) ,
  (intArray.full ( &( "pre" ) ) 64 prefixes)
  ** (intArray.full a n values)
|--
  “ (r < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 60) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= mid) ” &&
  “ ((mid + 1) < n) ” &&
  “ ((mid + 1) <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= INT_MAX) ” &&
  “ (PrefixXorTable values prefixes n) ” &&
  “ (BruteSearchState values l mid r ans) ”
  &&  (((( &( "pre" ) ) + (l * sizeof(INT)))) # Int |-> ((Znth l prefixes (0 : Int))))
  ** (intArray.missing_i ( &( "pre" ) ) l (0 : Int) 64 prefixes)
  ** (intArray.full a n values)

noncomputable def solver_partial_solve_wit_9 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (r < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= mid)) (PreH9 : ((mid + 1) < n)) (PreH10 : ((mid + 1) <= r)) (PreH11 : (r <= n)) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans <= INT_MAX)) (PreH14 : (PrefixXorTable values prefixes n)) (PreH15 : (BruteSearchState values l mid r ans)) ,
  (intArray.full ( &( "pre" ) ) 64 prefixes)
  ** (intArray.full a n values)
|--
  “ (r < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 60) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= mid) ” &&
  “ ((mid + 1) < n) ” &&
  “ ((mid + 1) <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= INT_MAX) ” &&
  “ (PrefixXorTable values prefixes n) ” &&
  “ (BruteSearchState values l mid r ans) ”
  &&  (((( &( "pre" ) ) + ((r + 1) * sizeof(INT)))) # Int |-> ((Znth (r + 1) prefixes (0 : Int))))
  ** (intArray.missing_i ( &( "pre" ) ) (r + 1) (0 : Int) 64 prefixes)
  ** (intArray.full a n values)

noncomputable def solver_partial_solve_wit_10 : Prop :=
  forall (values : (List Int)) (a : Int) (n : Int) (prefixes : (List Int)) (l : Int) (mid : Int) (r : Int) (ans : Int) ,
forall (PreH1 : (r < n)) (PreH2 : (n = ((@Zlength Int) (values)))) (PreH3 : (2 <= n)) (PreH4 : (n <= 60)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int))))) (PreH7 : ((0 : Int) <= l)) (PreH8 : (l <= mid)) (PreH9 : ((mid + 1) < n)) (PreH10 : ((mid + 1) <= r)) (PreH11 : (r <= n)) (PreH12 : ((0 : Int) <= ans)) (PreH13 : (ans <= INT_MAX)) (PreH14 : (PrefixXorTable values prefixes n)) (PreH15 : (BruteSearchState values l mid r ans)) ,
  (intArray.full ( &( "pre" ) ) 64 prefixes)
  ** (intArray.full a n values)
|--
  “ (r < n) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 60) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ ((k + 1) < n)) -> ((Znth k values (0 : Int)) <= (Znth (k + 1) values (0 : Int)))) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= mid) ” &&
  “ ((mid + 1) < n) ” &&
  “ ((mid + 1) <= r) ” &&
  “ (r <= n) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= INT_MAX) ” &&
  “ (PrefixXorTable values prefixes n) ” &&
  “ (BruteSearchState values l mid r ans) ”
  &&  (((( &( "pre" ) ) + ((mid + 1) * sizeof(INT)))) # Int |-> ((Znth (mid + 1) prefixes (0 : Int))))
  ** (intArray.missing_i ( &( "pre" ) ) (mid + 1) (0 : Int) 64 prefixes)
  ** (intArray.full a n values)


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
  proof_of_solver_entail_wit_12 : solver_entail_wit_12
  proof_of_solver_entail_wit_13 : solver_entail_wit_13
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
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2 : solver_entail_wit_2
  proof_of_solver_entail_wit_3 : solver_entail_wit_3
  proof_of_solver_entail_wit_4 : solver_entail_wit_4
  proof_of_solver_entail_wit_5 : solver_entail_wit_5
  proof_of_solver_entail_wit_6 : solver_entail_wit_6
  proof_of_solver_entail_wit_7 : solver_entail_wit_7
  proof_of_solver_entail_wit_8_1 : solver_entail_wit_8_1
  proof_of_solver_entail_wit_8_2 : solver_entail_wit_8_2
  proof_of_solver_entail_wit_9 : solver_entail_wit_9
  proof_of_solver_entail_wit_10 : solver_entail_wit_10
  proof_of_solver_entail_wit_11 : solver_entail_wit_11
  proof_of_solver_entail_wit_14 : solver_entail_wit_14
  proof_of_solver_entail_wit_15 : solver_entail_wit_15
  proof_of_solver_entail_wit_16_1 : solver_entail_wit_16_1
  proof_of_solver_entail_wit_16_2 : solver_entail_wit_16_2
  proof_of_solver_entail_wit_16_3 : solver_entail_wit_16_3
  proof_of_solver_return_wit_1 : solver_return_wit_1
  proof_of_solver_return_wit_2 : solver_return_wit_2
  proof_of_solver_return_wit_3 : solver_return_wit_3
  proof_of_solver_return_wit_4 : solver_return_wit_4

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P067_1415D_xor_gun_goal
