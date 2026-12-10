import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib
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
  forall (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 3000)) ,
  ((( &( "p" ) )) # Int |->_)
  ** (intArray.full ( &( "ndiv" ) ) 3005 ((@repeat_Z Int) ((0 : Int)) (3005)))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (n : Int) (counts : (List Int)) (p : Int) ,
forall (PreH1 : (p <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= (n + 1))) (PreH6 : (((@Zlength Int) (counts)) = 3005)) (PreH7 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 2))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))))) ∧ forall (q : Int), (((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) -> (In q ps)))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 counts)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (n : Int) (counts : (List Int)) (t : Int) (p : Int) (m : Int) ,
forall (PreH1 : (m <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= n)) (PreH6 : forall (a : Int), forall (b : Int), (((2 <= a) ∧ (p = (a * b))) -> (p <= a))) (PreH7 : (p <= m)) (PreH8 : (m <= (n + p))) (PreH9 : (1 <= t)) (PreH10 : (m = (p * t))) (PreH11 : (((@Zlength Int) (counts)) = 3005)) (PreH12 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 1))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))))) ∧ forall (q : Int), (((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))) -> (In q ps)))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 ((@replace_Znth Int) (m) (((Znth m counts (0 : Int)) + 1)) (counts)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ ((m + p) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (m + p)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (n : Int) (counts : (List Int)) (t : Int) (p : Int) (m : Int) ,
forall (PreH1 : (m <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= n)) (PreH6 : forall (a : Int), forall (b : Int), (((2 <= a) ∧ (p = (a * b))) -> (p <= a))) (PreH7 : (p <= m)) (PreH8 : (m <= (n + p))) (PreH9 : (1 <= t)) (PreH10 : (m = (p * t))) (PreH11 : (((@Zlength Int) (counts)) = 3005)) (PreH12 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 1))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))))) ∧ forall (q : Int), (((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))) -> (In q ps)))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 counts)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ (((Znth m counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth m counts (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (n : Int) (counts : (List Int)) (t : Int) (p : Int) (m : Int) ,
forall (PreH1 : (m <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= n)) (PreH6 : forall (a : Int), forall (b : Int), (((2 <= a) ∧ (p = (a * b))) -> (p <= a))) (PreH7 : (p <= m)) (PreH8 : (m <= (n + p))) (PreH9 : (1 <= t)) (PreH10 : (m = (p * t))) (PreH11 : (((@Zlength Int) (counts)) = 3005)) (PreH12 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 1))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))))) ∧ forall (q : Int), (((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))) -> (In q ps)))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 counts)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (n : Int) (counts : (List Int)) (t : Int) (p : Int) (m : Int) ,
forall (PreH1 : (m > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= n)) (PreH6 : forall (a : Int), forall (b : Int), (((2 <= a) ∧ (p = (a * b))) -> (p <= a))) (PreH7 : (p <= m)) (PreH8 : (m <= (n + p))) (PreH9 : (1 <= t)) (PreH10 : (m = (p * t))) (PreH11 : (((@Zlength Int) (counts)) = 3005)) (PreH12 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 1))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))))) ∧ forall (q : Int), (((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))) -> (In q ps)))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** (intArray.full ( &( "ndiv" ) ) 3005 counts)
|--
  “ ((p + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p + 1)) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (n : Int) (counts : (List Int)) (t : Int) (p : Int) (m : Int) ,
forall (PreH1 : (m > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= n)) (PreH6 : forall (a : Int), forall (b : Int), (((2 <= a) ∧ (p = (a * b))) -> (p <= a))) (PreH7 : (p <= m)) (PreH8 : (m <= (n + p))) (PreH9 : (1 <= t)) (PreH10 : (m = (p * t))) (PreH11 : (((@Zlength Int) (counts)) = 3005)) (PreH12 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 1))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))))) ∧ forall (q : Int), (((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))) -> (In q ps)))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** (intArray.full ( &( "ndiv" ) ) 3005 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (n : Int) (counts : (List Int)) (p : Int) ,
forall (PreH1 : ((Znth p counts (0 : Int)) ≠ (0 : Int))) (PreH2 : (p <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (2 <= p)) (PreH6 : (p <= (n + 1))) (PreH7 : (((@Zlength Int) (counts)) = 3005)) (PreH8 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 2))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))))) ∧ forall (q : Int), (((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) -> (In q ps)))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 counts)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
|--
  “ ((p + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p + 1)) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (n : Int) (counts : (List Int)) (p : Int) ,
forall (PreH1 : ((Znth p counts (0 : Int)) ≠ (0 : Int))) (PreH2 : (p <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (2 <= p)) (PreH6 : (p <= (n + 1))) (PreH7 : (((@Zlength Int) (counts)) = 3005)) (PreH8 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 2))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))))) ∧ forall (q : Int), (((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) -> (In q ps)))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 counts)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Int |-> (p))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (n : Int) (counts : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 3000)) (PreH3 : (((@Zlength Int) (counts)) = 3005)) (PreH4 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x))))))) ,
  ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full ( &( "ndiv" ) ) 3005 counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (n : Int) (counts : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 3000)) (PreH3 : (((@Zlength Int) (counts)) = 3005)) (PreH4 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x))))))) ,
  ((( &( "v" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full ( &( "ndiv" ) ) 3005 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (n : Int) (counts : (List Int)) (v : Int) (cnt : Int) ,
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (1 <= v)) (PreH5 : (v <= (n + 1))) (PreH6 : ((0 : Int) <= cnt)) (PreH7 : (cnt <= (v - 1))) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  (v - 1) cnt)) (PreH9 : (((@Zlength Int) (counts)) = 3005)) (PreH10 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x))))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 counts)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (n : Int) (counts : (List Int)) (v : Int) (cnt : Int) ,
forall (PreH1 : ((Znth v counts (0 : Int)) = 2)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (1 <= v)) (PreH6 : (v <= (n + 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= (v - 1))) (PreH9 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  (v - 1) cnt)) (PreH10 : (((@Zlength Int) (counts)) = 3005)) (PreH11 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x))))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 counts)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
|--
  “ ((cnt + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cnt + 1)) ”

noncomputable def solver_safety_wit_14 : Prop :=
  forall (n : Int) (counts : (List Int)) (v : Int) (cnt : Int) ,
forall (PreH1 : ((Znth v counts (0 : Int)) = 2)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (1 <= v)) (PreH6 : (v <= (n + 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= (v - 1))) (PreH9 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  (v - 1) cnt)) (PreH10 : (((@Zlength Int) (counts)) = 3005)) (PreH11 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x))))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 counts)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 : Prop :=
  forall (n : Int) (counts : (List Int)) (v : Int) (cnt : Int) ,
forall (PreH1 : ((Znth v counts (0 : Int)) = 2)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (1 <= v)) (PreH6 : (v <= (n + 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= (v - 1))) (PreH9 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  (v - 1) cnt)) (PreH10 : (((@Zlength Int) (counts)) = 3005)) (PreH11 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x))))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 counts)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> ((cnt + 1)))
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def solver_safety_wit_16 : Prop :=
  forall (n : Int) (counts : (List Int)) (v : Int) (cnt : Int) ,
forall (PreH1 : ((Znth v counts (0 : Int)) = 2)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (1 <= v)) (PreH6 : (v <= (n + 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= (v - 1))) (PreH9 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  (v - 1) cnt)) (PreH10 : (((@Zlength Int) (counts)) = 3005)) (PreH11 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x))))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 counts)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> ((cnt + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_17 : Prop :=
  forall (n : Int) (counts : (List Int)) (v : Int) (cnt : Int) ,
forall (PreH1 : ((Znth v counts (0 : Int)) ≠ 2)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (1 <= v)) (PreH6 : (v <= (n + 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= (v - 1))) (PreH9 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  (v - 1) cnt)) (PreH10 : (((@Zlength Int) (counts)) = 3005)) (PreH11 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x))))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 counts)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def solver_safety_wit_18 : Prop :=
  forall (n : Int) (counts : (List Int)) (v : Int) (cnt : Int) ,
forall (PreH1 : ((Znth v counts (0 : Int)) ≠ 2)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (1 <= v)) (PreH6 : (v <= (n + 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= (v - 1))) (PreH9 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  (v - 1) cnt)) (PreH10 : (((@Zlength Int) (counts)) = 3005)) (PreH11 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x))))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 counts)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 3000)) ,
  (intArray.full ( &( "ndiv" ) ) 3005 ((@repeat_Z Int) ((0 : Int)) (3005)))
|--
  EX counts : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 3000) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= (n + 1)) ” &&
  “ (((@Zlength Int) (counts)) = 3005) ” &&
  “ forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (2 - 2))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ (q < 2)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))))) ∧ forall (q : Int), (((((2 <= q) ∧ (q < 2)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) -> (In q ps))))) ”
  &&  (intArray.full ( &( "ndiv" ) ) 3005 counts)
) ∨
(
forall (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 3000)) ,
  TT && emp 
|--
  “ forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x ((@repeat_Z Int) ((0 : Int)) (3005)) (0 : Int))) ∧ ((Znth x ((@repeat_Z Int) ((0 : Int)) (3005)) (0 : Int)) <= (2 - 2))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x ((@repeat_Z Int) ((0 : Int)) (3005)) (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ (q < 2)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))))) ∧ forall (q : Int), (((((2 <= q) ∧ (q < 2)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) -> (In q ps))))) ” &&
  “ (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (3005)))) = 3005) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 3000)) ,
  forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x ((@repeat_Z Int) ((0 : Int)) (3005)) (0 : Int))) ∧ ((Znth x ((@repeat_Z Int) ((0 : Int)) (3005)) (0 : Int)) <= (2 - 2))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x ((@repeat_Z Int) ((0 : Int)) (3005)) (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ (q < 2)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))))) ∧ forall (q : Int), (((((2 <= q) ∧ (q < 2)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) -> (In q ps)))))

noncomputable def solver_entail_wit_1_split_goal_2 : Prop :=
  forall (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 3000)) ,
  (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (3005)))) = 3005)

noncomputable def solver_entail_wit_2 : Prop :=
  (
forall (n : Int) (counts : (List Int)) (p : Int) ,
forall (PreH1 : ((Znth p counts (0 : Int)) = (0 : Int))) (PreH2 : (p <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (2 <= p)) (PreH6 : (p <= (n + 1))) (PreH7 : (((@Zlength Int) (counts)) = 3005)) (PreH8 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 2))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))))) ∧ forall (q : Int), (((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) -> (In q ps)))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 counts)
|--
  EX counts_2 : (List Int), EX t : Int,
  “ (1 <= n) ” &&
  “ (n <= 3000) ” &&
  “ (2 <= p) ” &&
  “ (p <= n) ” &&
  “ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (p = (a * b))) -> (p <= a)) ” &&
  “ (p <= p) ” &&
  “ (p <= (n + p)) ” &&
  “ (1 <= t) ” &&
  “ (p = (p * t)) ” &&
  “ (((@Zlength Int) (counts_2)) = 3005) ” &&
  “ forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts_2 (0 : Int))) ∧ ((Znth x counts_2 (0 : Int)) <= (p - 1))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts_2 (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < p)))))) ∧ forall (q : Int), (((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < p)))) -> (In q ps))))) ”
  &&  (intArray.full ( &( "ndiv" ) ) 3005 counts_2)
) ∨
(
forall (n : Int) (counts : (List Int)) (p : Int) ,
forall (PreH1 : ((Znth p counts (0 : Int)) = (0 : Int))) (PreH2 : (p <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (2 <= p)) (PreH6 : (p <= (n + 1))) (PreH7 : (((@Zlength Int) (counts)) = 3005)) (PreH8 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 2))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))))) ∧ forall (q : Int), (((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) -> (In q ps)))))) ,
  TT && emp 
|--
  EX t : Int,
  “ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (p = (a * b))) -> (p <= a)) ” &&
  “ (p <= p) ” &&
  “ (p <= (n + p)) ” &&
  “ (1 <= t) ” &&
  “ (p = (p * t)) ” &&
  “ forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 1))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < p)))))) ∧ forall (q : Int), (((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < p)))) -> (In q ps))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_3 : Prop :=
  (
forall (n : Int) (counts : (List Int)) (t : Int) (p : Int) (m : Int) ,
forall (PreH1 : (m <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= n)) (PreH6 : forall (a : Int), forall (b : Int), (((2 <= a) ∧ (p = (a * b))) -> (p <= a))) (PreH7 : (p <= m)) (PreH8 : (m <= (n + p))) (PreH9 : (1 <= t)) (PreH10 : (m = (p * t))) (PreH11 : (((@Zlength Int) (counts)) = 3005)) (PreH12 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 1))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))))) ∧ forall (q : Int), (((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))) -> (In q ps)))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 ((@replace_Znth Int) (m) (((Znth m counts (0 : Int)) + 1)) (counts)))
|--
  EX counts_2 : (List Int), EX t_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 3000) ” &&
  “ (2 <= p) ” &&
  “ (p <= n) ” &&
  “ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (p = (a * b))) -> (p <= a)) ” &&
  “ (p <= (m + p)) ” &&
  “ ((m + p) <= (n + p)) ” &&
  “ (1 <= t_2) ” &&
  “ ((m + p) = (p * t_2)) ” &&
  “ (((@Zlength Int) (counts_2)) = 3005) ” &&
  “ forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts_2 (0 : Int))) ∧ ((Znth x counts_2 (0 : Int)) <= (p - 1))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts_2 (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < (m + p))))))) ∧ forall (q : Int), (((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < (m + p))))) -> (In q ps))))) ”
  &&  (intArray.full ( &( "ndiv" ) ) 3005 counts_2)
) ∨
(
forall (n : Int) (counts : (List Int)) (t : Int) (p : Int) (m : Int) ,
forall (PreH1 : (m <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= n)) (PreH6 : forall (a : Int), forall (b : Int), (((2 <= a) ∧ (p = (a * b))) -> (p <= a))) (PreH7 : (p <= m)) (PreH8 : (m <= (n + p))) (PreH9 : (1 <= t)) (PreH10 : (m = (p * t))) (PreH11 : (((@Zlength Int) (counts)) = 3005)) (PreH12 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 1))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))))) ∧ forall (q : Int), (((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))) -> (In q ps)))))) ,
  TT && emp 
|--
  EX t_2 : Int,
  “ (p <= ((p * t) + p)) ” &&
  “ (((p * t) + p) <= (n + p)) ” &&
  “ (1 <= t_2) ” &&
  “ (((p * t) + p) = (p * t_2)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((p * t)) (((Znth (p * t) counts (0 : Int)) + 1)) (counts)))) = 3005) ” &&
  “ forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x ((@replace_Znth Int) ((p * t)) (((Znth (p * t) counts (0 : Int)) + 1)) (counts)) (0 : Int))) ∧ ((Znth x ((@replace_Znth Int) ((p * t)) (((Znth (p * t) counts (0 : Int)) + 1)) (counts)) (0 : Int)) <= (p - 1))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x ((@replace_Znth Int) ((p * t)) (((Znth (p * t) counts (0 : Int)) + 1)) (counts)) (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < ((p * t) + p))))))) ∧ forall (q : Int), (((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < ((p * t) + p))))) -> (In q ps))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_4 : Prop :=
  (
forall (n : Int) (counts : (List Int)) (p : Int) ,
forall (PreH1 : (p > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= (n + 1))) (PreH6 : (((@Zlength Int) (counts)) = 3005)) (PreH7 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 2))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))))) ∧ forall (q : Int), (((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) -> (In q ps)))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 counts)
|--
  EX counts_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 3000) ” &&
  “ (((@Zlength Int) (counts_2)) = 3005) ” &&
  “ forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts_2 (0 : Int))) ∧ ((Znth x counts_2 (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts_2 (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts_2 (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x)))))) ”
  &&  (intArray.full ( &( "ndiv" ) ) 3005 counts_2)
) ∨
(
forall (n : Int) (counts : (List Int)) (p : Int) ,
forall (PreH1 : (p > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= (n + 1))) (PreH6 : (((@Zlength Int) (counts)) = 3005)) (PreH7 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 2))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))))) ∧ forall (q : Int), (((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) -> (In q ps)))))) ,
  TT && emp 
|--
  “ forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 : Prop :=
  forall (n : Int) (counts : (List Int)) (p : Int) ,
forall (PreH1 : (p > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= (n + 1))) (PreH6 : (((@Zlength Int) (counts)) = 3005)) (PreH7 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 2))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))))) ∧ forall (q : Int), (((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) -> (In q ps)))))) ,
  forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x))))))

noncomputable def solver_entail_wit_5_1 : Prop :=
  (
forall (n : Int) (counts : (List Int)) (t : Int) (p : Int) (m : Int) ,
forall (PreH1 : (m > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= n)) (PreH6 : forall (a : Int), forall (b : Int), (((2 <= a) ∧ (p = (a * b))) -> (p <= a))) (PreH7 : (p <= m)) (PreH8 : (m <= (n + p))) (PreH9 : (1 <= t)) (PreH10 : (m = (p * t))) (PreH11 : (((@Zlength Int) (counts)) = 3005)) (PreH12 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 1))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))))) ∧ forall (q : Int), (((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))) -> (In q ps)))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 counts)
|--
  EX counts_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 3000) ” &&
  “ (2 <= (p + 1)) ” &&
  “ ((p + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (counts_2)) = 3005) ” &&
  “ forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts_2 (0 : Int))) ∧ ((Znth x counts_2 (0 : Int)) <= ((p + 1) - 2))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts_2 (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ (q < (p + 1))) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))))) ∧ forall (q : Int), (((((2 <= q) ∧ (q < (p + 1))) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) -> (In q ps))))) ”
  &&  (intArray.full ( &( "ndiv" ) ) 3005 counts_2)
) ∨
(
forall (n : Int) (counts : (List Int)) (t : Int) (p : Int) (m : Int) ,
forall (PreH1 : (m > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= n)) (PreH6 : forall (a : Int), forall (b : Int), (((2 <= a) ∧ (p = (a * b))) -> (p <= a))) (PreH7 : (p <= m)) (PreH8 : (m <= (n + p))) (PreH9 : (1 <= t)) (PreH10 : (m = (p * t))) (PreH11 : (((@Zlength Int) (counts)) = 3005)) (PreH12 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 1))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))))) ∧ forall (q : Int), (((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))) -> (In q ps)))))) ,
  TT && emp 
|--
  “ forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= ((p + 1) - 2))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ (q < (p + 1))) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))))) ∧ forall (q : Int), (((((2 <= q) ∧ (q < (p + 1))) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) -> (In q ps))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_1_split_goal_1 : Prop :=
  forall (n : Int) (counts : (List Int)) (t : Int) (p : Int) (m : Int) ,
forall (PreH1 : (m > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= n)) (PreH6 : forall (a : Int), forall (b : Int), (((2 <= a) ∧ (p = (a * b))) -> (p <= a))) (PreH7 : (p <= m)) (PreH8 : (m <= (n + p))) (PreH9 : (1 <= t)) (PreH10 : (m = (p * t))) (PreH11 : (((@Zlength Int) (counts)) = 3005)) (PreH12 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 1))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))))) ∧ forall (q : Int), (((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))) -> (In q ps)))))) ,
  forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= ((p + 1) - 2))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ (q < (p + 1))) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))))) ∧ forall (q : Int), (((((2 <= q) ∧ (q < (p + 1))) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) -> (In q ps)))))

noncomputable def solver_entail_wit_5_2 : Prop :=
  (
forall (n : Int) (counts : (List Int)) (p : Int) ,
forall (PreH1 : ((Znth p counts (0 : Int)) ≠ (0 : Int))) (PreH2 : (p <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (2 <= p)) (PreH6 : (p <= (n + 1))) (PreH7 : (((@Zlength Int) (counts)) = 3005)) (PreH8 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 2))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))))) ∧ forall (q : Int), (((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) -> (In q ps)))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 counts)
|--
  EX counts_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 3000) ” &&
  “ (2 <= (p + 1)) ” &&
  “ ((p + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (counts_2)) = 3005) ” &&
  “ forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts_2 (0 : Int))) ∧ ((Znth x counts_2 (0 : Int)) <= ((p + 1) - 2))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts_2 (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ (q < (p + 1))) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))))) ∧ forall (q : Int), (((((2 <= q) ∧ (q < (p + 1))) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) -> (In q ps))))) ”
  &&  (intArray.full ( &( "ndiv" ) ) 3005 counts_2)
) ∨
(
forall (n : Int) (counts : (List Int)) (p : Int) ,
forall (PreH1 : ((Znth p counts (0 : Int)) ≠ (0 : Int))) (PreH2 : (p <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (2 <= p)) (PreH6 : (p <= (n + 1))) (PreH7 : (((@Zlength Int) (counts)) = 3005)) (PreH8 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 2))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))))) ∧ forall (q : Int), (((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) -> (In q ps)))))) ,
  TT && emp 
|--
  “ forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= ((p + 1) - 2))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ (q < (p + 1))) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))))) ∧ forall (q : Int), (((((2 <= q) ∧ (q < (p + 1))) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) -> (In q ps))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_2_split_goal_1 : Prop :=
  forall (n : Int) (counts : (List Int)) (p : Int) ,
forall (PreH1 : ((Znth p counts (0 : Int)) ≠ (0 : Int))) (PreH2 : (p <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (2 <= p)) (PreH6 : (p <= (n + 1))) (PreH7 : (((@Zlength Int) (counts)) = 3005)) (PreH8 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 2))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))))) ∧ forall (q : Int), (((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) -> (In q ps)))))) ,
  forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= ((p + 1) - 2))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ (q < (p + 1))) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))))) ∧ forall (q : Int), (((((2 <= q) ∧ (q < (p + 1))) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) -> (In q ps)))))

noncomputable def solver_entail_wit_6 : Prop :=
  (
forall (n : Int) (counts : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 3000)) (PreH3 : (((@Zlength Int) (counts)) = 3005)) (PreH4 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x))))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 counts)
|--
  EX counts_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 3000) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (1 - 1)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  (1 - 1) (0 : Int)) ” &&
  “ (((@Zlength Int) (counts_2)) = 3005) ” &&
  “ forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts_2 (0 : Int))) ∧ ((Znth x counts_2 (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts_2 (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts_2 (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x)))))) ”
  &&  (intArray.full ( &( "ndiv" ) ) 3005 counts_2)
) ∨
(
forall (n : Int) (counts : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 3000)) (PreH3 : (((@Zlength Int) (counts)) = 3005)) (PreH4 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x))))))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  (1 - 1) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 : Prop :=
  forall (n : Int) (counts : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 3000)) (PreH3 : (((@Zlength Int) (counts)) = 3005)) (PreH4 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x))))))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  (1 - 1) (0 : Int))

noncomputable def solver_entail_wit_7_1 : Prop :=
  (
forall (n : Int) (counts : (List Int)) (v : Int) (cnt : Int) ,
forall (PreH1 : ((Znth v counts (0 : Int)) = 2)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (1 <= v)) (PreH6 : (v <= (n + 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= (v - 1))) (PreH9 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  (v - 1) cnt)) (PreH10 : (((@Zlength Int) (counts)) = 3005)) (PreH11 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x))))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 counts)
|--
  EX counts_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 3000) ” &&
  “ (1 <= (v + 1)) ” &&
  “ ((v + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= (cnt + 1)) ” &&
  “ ((cnt + 1) <= ((v + 1) - 1)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  ((v + 1) - 1) (cnt + 1)) ” &&
  “ (((@Zlength Int) (counts_2)) = 3005) ” &&
  “ forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts_2 (0 : Int))) ∧ ((Znth x counts_2 (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts_2 (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts_2 (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x)))))) ”
  &&  (intArray.full ( &( "ndiv" ) ) 3005 counts_2)
) ∨
(
forall (n : Int) (counts : (List Int)) (v : Int) (cnt : Int) ,
forall (PreH1 : ((Znth v counts (0 : Int)) = 2)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (1 <= v)) (PreH6 : (v <= (n + 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= (v - 1))) (PreH9 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  (v - 1) cnt)) (PreH10 : (((@Zlength Int) (counts)) = 3005)) (PreH11 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x))))))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  ((v + 1) - 1) (cnt + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_1_split_goal_1 : Prop :=
  forall (n : Int) (counts : (List Int)) (v : Int) (cnt : Int) ,
forall (PreH1 : ((Znth v counts (0 : Int)) = 2)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (1 <= v)) (PreH6 : (v <= (n + 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= (v - 1))) (PreH9 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  (v - 1) cnt)) (PreH10 : (((@Zlength Int) (counts)) = 3005)) (PreH11 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x))))))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  ((v + 1) - 1) (cnt + 1))

noncomputable def solver_entail_wit_7_2 : Prop :=
  (
forall (n : Int) (counts : (List Int)) (v : Int) (cnt : Int) ,
forall (PreH1 : ((Znth v counts (0 : Int)) ≠ 2)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (1 <= v)) (PreH6 : (v <= (n + 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= (v - 1))) (PreH9 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  (v - 1) cnt)) (PreH10 : (((@Zlength Int) (counts)) = 3005)) (PreH11 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x))))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 counts)
|--
  EX counts_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 3000) ” &&
  “ (1 <= (v + 1)) ” &&
  “ ((v + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= ((v + 1) - 1)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  ((v + 1) - 1) cnt) ” &&
  “ (((@Zlength Int) (counts_2)) = 3005) ” &&
  “ forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts_2 (0 : Int))) ∧ ((Znth x counts_2 (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts_2 (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts_2 (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x)))))) ”
  &&  (intArray.full ( &( "ndiv" ) ) 3005 counts_2)
) ∨
(
forall (n : Int) (counts : (List Int)) (v : Int) (cnt : Int) ,
forall (PreH1 : ((Znth v counts (0 : Int)) ≠ 2)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (1 <= v)) (PreH6 : (v <= (n + 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= (v - 1))) (PreH9 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  (v - 1) cnt)) (PreH10 : (((@Zlength Int) (counts)) = 3005)) (PreH11 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x))))))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  ((v + 1) - 1) cnt) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_2_split_goal_1 : Prop :=
  forall (n : Int) (counts : (List Int)) (v : Int) (cnt : Int) ,
forall (PreH1 : ((Znth v counts (0 : Int)) ≠ 2)) (PreH2 : (v <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 3000)) (PreH5 : (1 <= v)) (PreH6 : (v <= (n + 1))) (PreH7 : ((0 : Int) <= cnt)) (PreH8 : (cnt <= (v - 1))) (PreH9 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  (v - 1) cnt)) (PreH10 : (((@Zlength Int) (counts)) = 3005)) (PreH11 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x))))))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  ((v + 1) - 1) cnt)

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (n : Int) (counts : (List Int)) (v : Int) (cnt : Int) ,
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (1 <= v)) (PreH5 : (v <= (n + 1))) (PreH6 : ((0 : Int) <= cnt)) (PreH7 : (cnt <= (v - 1))) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  (v - 1) cnt)) (PreH9 : (((@Zlength Int) (counts)) = 3005)) (PreH10 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x))))))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  n cnt) ”
  &&  emp
) ∨
(
forall (n : Int) (counts : (List Int)) (v : Int) (cnt : Int) ,
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (1 <= v)) (PreH5 : (v <= (n + 1))) (PreH6 : ((0 : Int) <= cnt)) (PreH7 : (cnt <= (v - 1))) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  (v - 1) cnt)) (PreH9 : (((@Zlength Int) (counts)) = 3005)) (PreH10 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x))))))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  n cnt) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 : Prop :=
  forall (n : Int) (counts : (List Int)) (v : Int) (cnt : Int) ,
forall (PreH1 : (v > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (1 <= v)) (PreH5 : (v <= (n + 1))) (PreH6 : ((0 : Int) <= cnt)) (PreH7 : (cnt <= (v - 1))) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  (v - 1) cnt)) (PreH9 : (((@Zlength Int) (counts)) = 3005)) (PreH10 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x))))))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  n cnt)

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (n : Int) (counts : (List Int)) (p : Int) ,
forall (PreH1 : (p <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= (n + 1))) (PreH6 : (((@Zlength Int) (counts)) = 3005)) (PreH7 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 2))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))))) ∧ forall (q : Int), (((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) -> (In q ps)))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 counts)
|--
  “ (p <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 3000) ” &&
  “ (2 <= p) ” &&
  “ (p <= (n + 1)) ” &&
  “ (((@Zlength Int) (counts)) = 3005) ” &&
  “ forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 2))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))))) ∧ forall (q : Int), (((((2 <= q) ∧ (q < p)) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) -> (In q ps))))) ”
  &&  (((( &( "ndiv" ) ) + (p * sizeof(INT)))) # Int |-> ((Znth p counts (0 : Int))))
  ** (intArray.missing_i ( &( "ndiv" ) ) p (0 : Int) 3005 counts)

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (n : Int) (counts : (List Int)) (t : Int) (p : Int) (m : Int) ,
forall (PreH1 : (m <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= n)) (PreH6 : forall (a : Int), forall (b : Int), (((2 <= a) ∧ (p = (a * b))) -> (p <= a))) (PreH7 : (p <= m)) (PreH8 : (m <= (n + p))) (PreH9 : (1 <= t)) (PreH10 : (m = (p * t))) (PreH11 : (((@Zlength Int) (counts)) = 3005)) (PreH12 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 1))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))))) ∧ forall (q : Int), (((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))) -> (In q ps)))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 counts)
|--
  “ (m <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 3000) ” &&
  “ (2 <= p) ” &&
  “ (p <= n) ” &&
  “ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (p = (a * b))) -> (p <= a)) ” &&
  “ (p <= m) ” &&
  “ (m <= (n + p)) ” &&
  “ (1 <= t) ” &&
  “ (m = (p * t)) ” &&
  “ (((@Zlength Int) (counts)) = 3005) ” &&
  “ forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 1))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))))) ∧ forall (q : Int), (((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))) -> (In q ps))))) ”
  &&  (((( &( "ndiv" ) ) + (m * sizeof(INT)))) # Int |-> ((Znth m counts (0 : Int))))
  ** (intArray.missing_i ( &( "ndiv" ) ) m (0 : Int) 3005 counts)

noncomputable def solver_partial_solve_wit_3 : Prop :=
  forall (n : Int) (counts : (List Int)) (t : Int) (p : Int) (m : Int) ,
forall (PreH1 : (m <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (2 <= p)) (PreH5 : (p <= n)) (PreH6 : forall (a : Int), forall (b : Int), (((2 <= a) ∧ (p = (a * b))) -> (p <= a))) (PreH7 : (p <= m)) (PreH8 : (m <= (n + p))) (PreH9 : (1 <= t)) (PreH10 : (m = (p * t))) (PreH11 : (((@Zlength Int) (counts)) = 3005)) (PreH12 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 1))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))))) ∧ forall (q : Int), (((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))) -> (In q ps)))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 counts)
|--
  “ (m <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 3000) ” &&
  “ (2 <= p) ” &&
  “ (p <= n) ” &&
  “ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (p = (a * b))) -> (p <= a)) ” &&
  “ (p <= m) ” &&
  “ (m <= (n + p)) ” &&
  “ (1 <= t) ” &&
  “ (m = (p * t)) ” &&
  “ (((@Zlength Int) (counts)) = 3005) ” &&
  “ forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (p - 1))) ∧ exists (ps : (List Int)), ((((((@Zlength Int) (ps)) = (Znth x counts (0 : Int))) ∧ (NoDup ps)) ∧ forall (q : Int), ((In q ps) -> ((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))))) ∧ forall (q : Int), (((((2 <= q) ∧ forall (a : Int), forall (b : Int), (((2 <= a) ∧ (q = (a * b))) -> (q <= a))) ∧ exists (k : Int), ((1 <= k) ∧ (x = (q * k)))) ∧ ((q < p) ∨ ((q = p) ∧ (x < m)))) -> (In q ps))))) ”
  &&  (((( &( "ndiv" ) ) + (m * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "ndiv" ) ) m (0 : Int) 3005 counts)

noncomputable def solver_partial_solve_wit_4 : Prop :=
  forall (n : Int) (counts : (List Int)) (v : Int) (cnt : Int) ,
forall (PreH1 : (v <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 3000)) (PreH4 : (1 <= v)) (PreH5 : (v <= (n + 1))) (PreH6 : ((0 : Int) <= cnt)) (PreH7 : (cnt <= (v - 1))) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  (v - 1) cnt)) (PreH9 : (((@Zlength Int) (counts)) = 3005)) (PreH10 : forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x))))))) ,
  (intArray.full ( &( "ndiv" ) ) 3005 counts)
|--
  “ (v <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 3000) ” &&
  “ (1 <= v) ” &&
  “ (v <= (n + 1)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= (v - 1)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib.Spec  (v - 1) cnt) ” &&
  “ (((@Zlength Int) (counts)) = 3005) ” &&
  “ forall (x : Int), (((1 <= x) ∧ (x <= n)) -> ((((0 : Int) <= (Znth x counts (0 : Int))) ∧ ((Znth x counts (0 : Int)) <= (n - 1))) ∧ ((((Znth x counts (0 : Int)) = 2) ∧ (AlmostPrime x)) ∨ (((Znth x counts (0 : Int)) ≠ 2) ∧ ¬((AlmostPrime x)))))) ”
  &&  (((( &( "ndiv" ) ) + (v * sizeof(INT)))) # Int |-> ((Znth v counts (0 : Int))))
  ** (intArray.missing_i ( &( "ndiv" ) ) v (0 : Int) 3005 counts)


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
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2 : solver_entail_wit_2
  proof_of_solver_entail_wit_3 : solver_entail_wit_3
  proof_of_solver_entail_wit_4 : solver_entail_wit_4
  proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1
  proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2
  proof_of_solver_entail_wit_6 : solver_entail_wit_6
  proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1
  proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2
  proof_of_solver_return_wit_1 : solver_return_wit_1

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_goal
