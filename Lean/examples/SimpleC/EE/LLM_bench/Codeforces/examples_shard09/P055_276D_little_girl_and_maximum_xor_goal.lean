import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_lib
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
  forall (l : Int) (r : Int) ,
forall (PreH1 : (1 <= l)) (PreH2 : (l <= r)) (PreH3 : (r <= 1000000000000000000)) ,
  ((( &( "x" ) )) # UInt64 |-> ((Z.lxor l r)))
  ** ((( &( "l" ) )) # UInt64 |-> (l))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (l : Int) (r : Int) ,
forall (PreH1 : ((Z.lxor l r) = (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) ,
  ((( &( "x" ) )) # UInt64 |-> ((Z.lxor l r)))
  ** ((( &( "l" ) )) # UInt64 |-> (l))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (l : Int) (r : Int) ,
forall (PreH1 : ((Z.lxor l r) ≠ (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) ,
  ((( &( "b" ) )) # Int |->_)
  ** ((( &( "x" ) )) # UInt64 |-> ((Z.lxor l r)))
  ** ((( &( "l" ) )) # UInt64 |-> (l))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
|--
  “ (63 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 63) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : (1 <= l)) (PreH2 : (l <= r)) (PreH3 : (r <= 1000000000000000000)) (PreH4 : ((0 : Int) < x)) (PreH5 : (x <= 18446744073709551615)) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 63)) (PreH8 : (HighestBitScan l r x b)) ,
  ((( &( "l" ) )) # UInt64 |-> (l))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ (b <= 63) ” &&
  “ ((0 : Int) <= b) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr x b) 1) = (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) (PreH5 : ((0 : Int) < x)) (PreH6 : (x <= 18446744073709551615)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 63)) (PreH9 : (HighestBitScan l r x b)) ,
  ((( &( "l" ) )) # UInt64 |-> (l))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ ((b - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (b - 1)) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr x b) 1) = (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) (PreH5 : ((0 : Int) < x)) (PreH6 : (x <= 18446744073709551615)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 63)) (PreH9 : (HighestBitScan l r x b)) ,
  ((( &( "l" ) )) # UInt64 |-> (l))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr x b) 1) ≠ (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) (PreH5 : ((0 : Int) < x)) (PreH6 : (x <= 18446744073709551615)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 63)) (PreH9 : (HighestBitScan l r x b)) ,
  ((( &( "l" ) )) # UInt64 |-> (l))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ (63 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 63) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : (b ≠ 63)) (PreH2 : ((Z.land (Z.shiftr x b) 1) ≠ (0 : Int))) (PreH3 : (1 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= 1000000000000000000)) (PreH6 : ((0 : Int) < x)) (PreH7 : (x <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 63)) (PreH10 : (HighestBitScan l r x b)) ,
  ((( &( "l" ) )) # UInt64 |-> (l))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ ((b + 1) <= 63) ” &&
  “ ((0 : Int) <= (b + 1)) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : (b ≠ 63)) (PreH2 : ((Z.land (Z.shiftr x b) 1) ≠ (0 : Int))) (PreH3 : (1 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= 1000000000000000000)) (PreH6 : ((0 : Int) < x)) (PreH7 : (x <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 63)) (PreH10 : (HighestBitScan l r x b)) ,
  ((( &( "l" ) )) # UInt64 |-> (l))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ ((b + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (b + 1)) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : (b ≠ 63)) (PreH2 : ((Z.land (Z.shiftr x b) 1) ≠ (0 : Int))) (PreH3 : (1 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= 1000000000000000000)) (PreH6 : ((0 : Int) < x)) (PreH7 : (x <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 63)) (PreH10 : (HighestBitScan l r x b)) ,
  ((( &( "l" ) )) # UInt64 |-> (l))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : (b ≠ 63)) (PreH2 : ((Z.land (Z.shiftr x b) 1) ≠ (0 : Int))) (PreH3 : (1 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= 1000000000000000000)) (PreH6 : ((0 : Int) < x)) (PreH7 : (x <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 63)) (PreH10 : (HighestBitScan l r x b)) ,
  ((( &( "l" ) )) # UInt64 |-> (l))
  ** ((( &( "r" ) )) # UInt64 |-> (r))
  ** ((( &( "x" ) )) # UInt64 |-> (x))
  ** ((( &( "b" ) )) # Int |-> (b))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (l : Int) (r : Int) ,
forall (PreH1 : ((Z.lxor l r) ≠ (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) ,
  TT && emp 
|--
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= 1000000000000000000) ” &&
  “ ((0 : Int) < (Z.lxor l r)) ” &&
  “ ((Z.lxor l r) <= 18446744073709551615) ” &&
  “ ((0 : Int) <= 63) ” &&
  “ (63 <= 63) ” &&
  “ (HighestBitScan l r (Z.lxor l r) 63) ”
  &&  emp
) ∨
(
forall (l : Int) (r : Int) ,
forall (PreH1 : ((Z.lxor l r) ≠ (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) ,
  TT && emp 
|--
  “ (HighestBitScan l r (Z.lxor l r) 63) ” &&
  “ ((Z.lxor l r) <= 18446744073709551615) ” &&
  “ ((0 : Int) < (Z.lxor l r)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (l : Int) (r : Int) ,
forall (PreH1 : ((Z.lxor l r) ≠ (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) ,
  (HighestBitScan l r (Z.lxor l r) 63)

noncomputable def solver_entail_wit_1_split_goal_2 : Prop :=
  forall (l : Int) (r : Int) ,
forall (PreH1 : ((Z.lxor l r) ≠ (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) ,
  ((Z.lxor l r) <= 18446744073709551615)

noncomputable def solver_entail_wit_1_split_goal_3 : Prop :=
  forall (l : Int) (r : Int) ,
forall (PreH1 : ((Z.lxor l r) ≠ (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) ,
  ((0 : Int) < (Z.lxor l r))

noncomputable def solver_entail_wit_2 : Prop :=
  (
forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr x b) 1) = (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) (PreH5 : ((0 : Int) < x)) (PreH6 : (x <= 18446744073709551615)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 63)) (PreH9 : (HighestBitScan l r x b)) ,
  TT && emp 
|--
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= 1000000000000000000) ” &&
  “ ((0 : Int) < x) ” &&
  “ (x <= 18446744073709551615) ” &&
  “ ((0 : Int) <= (b - 1)) ” &&
  “ ((b - 1) <= 63) ” &&
  “ (HighestBitScan l r x (b - 1)) ”
  &&  emp
) ∨
(
forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr x b) 1) = (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) (PreH5 : ((0 : Int) < x)) (PreH6 : (x <= 18446744073709551615)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 63)) (PreH9 : (HighestBitScan l r x b)) ,
  TT && emp 
|--
  “ (HighestBitScan l r x (b - 1)) ” &&
  “ ((0 : Int) <= (b - 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 : Prop :=
  forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr x b) 1) = (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) (PreH5 : ((0 : Int) < x)) (PreH6 : (x <= 18446744073709551615)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 63)) (PreH9 : (HighestBitScan l r x b)) ,
  (HighestBitScan l r x (b - 1))

noncomputable def solver_entail_wit_2_split_goal_2 : Prop :=
  forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr x b) 1) = (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) (PreH5 : ((0 : Int) < x)) (PreH6 : (x <= 18446744073709551615)) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b <= 63)) (PreH9 : (HighestBitScan l r x b)) ,
  ((0 : Int) <= (b - 1))

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : (b = 63)) (PreH2 : ((Z.land (Z.shiftr x b) 1) ≠ (0 : Int))) (PreH3 : (1 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= 1000000000000000000)) (PreH6 : ((0 : Int) < x)) (PreH7 : (x <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 63)) (PreH10 : (HighestBitScan l r x b)) ,
  TT && emp 
|--
  “ (Spec l r (unsigned_last_nbits ((Z.lnot (0 : Int))) (64))) ”
  &&  emp
) ∨
(
forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : (b = 63)) (PreH2 : ((Z.land (Z.shiftr x b) 1) ≠ (0 : Int))) (PreH3 : (1 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= 1000000000000000000)) (PreH6 : ((0 : Int) < x)) (PreH7 : (x <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 63)) (PreH10 : (HighestBitScan l r x b)) ,
  TT && emp 
|--
  “ (Spec l r (unsigned_last_nbits ((Z.lnot (0 : Int))) (64))) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 : Prop :=
  forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : (b = 63)) (PreH2 : ((Z.land (Z.shiftr x b) 1) ≠ (0 : Int))) (PreH3 : (1 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= 1000000000000000000)) (PreH6 : ((0 : Int) < x)) (PreH7 : (x <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 63)) (PreH10 : (HighestBitScan l r x b)) ,
  (Spec l r (unsigned_last_nbits ((Z.lnot (0 : Int))) (64)))

noncomputable def solver_return_wit_2 : Prop :=
  (
forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : (b ≠ 63)) (PreH2 : ((Z.land (Z.shiftr x b) 1) ≠ (0 : Int))) (PreH3 : (1 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= 1000000000000000000)) (PreH6 : ((0 : Int) < x)) (PreH7 : (x <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 63)) (PreH10 : (HighestBitScan l r x b)) ,
  TT && emp 
|--
  “ (Spec l r (unsigned_last_nbits (((unsigned_last_nbits ((Z.shiftl 1 (b + 1))) (64)) - 1)) (64))) ”
  &&  emp
) ∨
(
forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : (b ≠ 63)) (PreH2 : ((Z.land (Z.shiftr x b) 1) ≠ (0 : Int))) (PreH3 : (1 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= 1000000000000000000)) (PreH6 : ((0 : Int) < x)) (PreH7 : (x <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 63)) (PreH10 : (HighestBitScan l r x b)) ,
  TT && emp 
|--
  “ (Spec l r (unsigned_last_nbits (((unsigned_last_nbits ((Z.shiftl 1 (b + 1))) (64)) - 1)) (64))) ”
  &&  emp
)

noncomputable def solver_return_wit_2_split_goal_1 : Prop :=
  forall (l : Int) (r : Int) (x : Int) (b : Int) ,
forall (PreH1 : (b ≠ 63)) (PreH2 : ((Z.land (Z.shiftr x b) 1) ≠ (0 : Int))) (PreH3 : (1 <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= 1000000000000000000)) (PreH6 : ((0 : Int) < x)) (PreH7 : (x <= 18446744073709551615)) (PreH8 : ((0 : Int) <= b)) (PreH9 : (b <= 63)) (PreH10 : (HighestBitScan l r x b)) ,
  (Spec l r (unsigned_last_nbits (((unsigned_last_nbits ((Z.shiftl 1 (b + 1))) (64)) - 1)) (64)))

noncomputable def solver_return_wit_3 : Prop :=
  (
forall (l : Int) (r : Int) ,
forall (PreH1 : ((Z.lxor l r) = (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) ,
  TT && emp 
|--
  “ (Spec l r (0 : Int)) ”
  &&  emp
) ∨
(
forall (l : Int) (r : Int) ,
forall (PreH1 : ((Z.lxor l r) = (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) ,
  TT && emp 
|--
  “ (Spec l r (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_3_split_goal_1 : Prop :=
  forall (l : Int) (r : Int) ,
forall (PreH1 : ((Z.lxor l r) = (0 : Int))) (PreH2 : (1 <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= 1000000000000000000)) ,
  (Spec l r (0 : Int))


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
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2 : solver_entail_wit_2
  proof_of_solver_return_wit_1 : solver_return_wit_1
  proof_of_solver_return_wit_2 : solver_return_wit_2
  proof_of_solver_return_wit_3 : solver_return_wit_3

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P055_276D_little_girl_and_maximum_xor_goal
